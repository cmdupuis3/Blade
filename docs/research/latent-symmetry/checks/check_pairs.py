"""Do dynamics stop an encoder from inventing a symmetry? (plan cell T1, three dimensions)

A law gives a state and its next state; both are seen through one distortion. An
invertible encoder is trained to make so(3) or so(2) look exact, on pairs or (with a
third argument) on states alone. Symmetries are then counted on 2000 held-out states
and pairs; a symmetry of the dynamics turns both members of a pair together.

    python check_pairs.py [steps] [law,law,..] [states]     # needs jax; 45 to 150 s a run, four at once
"""
import os, sys
os.environ["XLA_FLAGS"] = "--xla_cpu_multi_thread_eigen=false"; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import jax, jax.numpy as J, numpy as np, time
from multiprocessing import get_context
import check_invented as ci

RES=.01;CLO=.1
def discover_steps(x,g,draws=400):
    """x: sample, step, coordinate. One (A,b) acts on every step."""
    n,S,d=x.shape;f=x.reshape(-1,d);f=f-f.mean(0);l,v=np.linalg.eigh(f.T@f/len(f));y=(f@v/np.sqrt(l)@v.T).reshape(n,S,d)
    z=y.reshape(n,S*d);s2=S*d/3;e=d+1;p=d*e;y1=np.concatenate([y,np.ones((n,S,1))],2)
    q=(z**2).sum(1);K=np.exp(-(q[:,None]+q-2*z@z.T)/2/s2);np.fill_diagonal(K,0)
    # field of basis (r,t) at a, step s: e_r y1[a,s,t].  own(a;r,t)=sum_s y[a,s,r]y1[a,s,t]
    # W(a,s,i,r,t)=sum_b K [delta_ir y1(b,s,t)/s2 - (z_a-z_b)_{si} * sum_s'(z_a-z_b)_{s'r} y1(b,s',t)/s2^2]
    Y1=y1.reshape(n,-1);KY=(K@Y1).reshape(n,S,e);C=np.einsum('bsr,bst->brt',y,y1).reshape(n,-1);k1=K.sum(1)
    KC=(K@C).reshape(n,d,e);KzC=(K@np.einsum('bi,bc->bic',z,C).reshape(n,-1)).reshape(n,S,d,d,e)
    KzY=(K@np.einsum('bi,bj->bij',z,Y1).reshape(n,-1)).reshape(n,S,d,S,e)
    W=np.einsum('ir,ast->asirt',np.eye(d),KY)/s2-(np.einsum('asi,aur,aut->asirt',y,y,KY)-np.einsum('aur,asiut->asirt',y,KzY)-np.einsum('asi,art->asirt',y,KC)+KzC)/s2**2
    H=np.einsum('asl,asirt->ilrt',y1,W).reshape(p,p)/n/(n-1);H=(H+H.T)/2;lam,V=np.linalg.eigh(H);B=V.T.reshape(p,d,e);k=d*(d-1)//2
    h=H.reshape(d,e,d,e);ref=np.mean([(h[i,j,i,j]+h[j,i,j,i]+2*h[i,j,j,i])/2 for i in range(d) for j in range(i)])
    f=np.einsum('irt,ast->iasr',B[:k],y1);P=np.einsum('iasr,asrqt,jqt->aij',f,W,B,optimize=True)/n/(n-1)
    w=np.where(g.random((draws,n))<.5,-1.,1.);Z=np.einsum('ca,aij->cij',w,P,optimize=True);base=[]
    for u in f.reshape(k,n,-1):
        c=u@z.T;s=(z*u).sum(1);m=K*(u@u.T/s2-(s[:,None]-c)*(c.T-s)/s2**2);base.append(((w@m)*w).sum(1)/n/(n-1))
    cb=np.cumsum(base,0);out=[]
    for m in range(1,k+1):
        nul=cb[m-1]-(Z[:,:m,m:]**2/np.maximum(lam[m:],1e-12)).sum((1,2));t=lam[:m].sum()
        out.append((int((nul>=t).sum()),3*nul.std()/ref/m,lam[m-1]/ref))
    hi=max([i+1 for i in range(k) if out[i][0]>=1]+[0]);lo=max([i+1 for i in range(k) if (1+out[i][0])/(draws+1)>.05]+[0])
    G=np.array([a/np.linalg.norm(a) for a in B[:max(hi,1),:,:d]]);cl=0.
    if hi>1:
        F=G.reshape(hi,-1)
        for a in G:
            for b in G:
                c=(a@b-b@a).ravel();cl+=c@c-((F@c)**2).sum()
        cl/=2*hi
    v=hi if hi==lo and (hi==0 or (out[hi-1][1]<=RES and cl<=CLO)) else -1
    return v,hi,lo,[(o[0],round(o[1],4),round(o[2],4)) for o in out],G

hv=lambda g,n:np.where(g.random(n)<.5,.5,1.5)[:,None]
def latent(law,n,g):
    z=g.normal(size=(n,3));s=hv(g,n)
    if law=='round':
        z=z*s;r2=(z*z).sum(1)[:,None];return z,z*1.4/np.sqrt(1+.5*r2)
    if law=='spindle':
        z=np.c_[z[:,:2]*s,z[:,2]];h=z[:,2];q=(z[:,:2]**2).sum(1);t=.9+.5*np.tanh(h);k=1/np.sqrt(1+.2*q)
        return z,np.c_[k*(np.cos(t)*z[:,0]-np.sin(t)*z[:,1]),k*(np.sin(t)*z[:,0]+np.cos(t)*z[:,1]),.7*h+.4*np.tanh(q-1.5)]
    z=np.c_[z[:,:1]*s,np.sign(z[:,1:2])*(1+.4*g.normal(size=(n,1))),z[:,2]]
    if law=='none':
        a,b,c=z.T;return z,np.c_[.6*a+.5*np.tanh(2*b),.7*b+.5*np.sin(1.5*c)+.2,.8*c-.5*np.tanh(a+.5*b)]
    if law=='still':
        a,b,c=z.T;return z,np.c_[.75*a+.5*np.tanh(b)**2,.45*b+.4*np.tanh(c),.6*c+.3*np.tanh(a)**2]
    if law=='apart':
        a,b,c=z.T;return z,np.c_[.95*a+.3*np.tanh(b)**2,.6*b+.2*np.tanh(c)**2,.25*c+.2*np.tanh(a)**2]
    if law=='shrink':return z,.6*z
def watch(z):   # observation, invertible: triangular warps
    a,b,c=z[:,0],z[:,1],z[:,2];a=a+.5*np.tanh(b)*b;c=c*np.exp(.4*np.tanh(a))+.5*np.sin(b);b=b+.5*np.tanh(c-.5*a);return np.c_[a,b,c]
def pairs(law,n,g):
    z,y=latent(law,n,g);return watch(z),watch(y),z,y
TRUE=dict(round=3,spindle=1,none=0,shrink=0,still=0,apart=0)

BATCH,BATCHES=256,4
def loss(p,X,tgt):               # X: sample, step, 3
    n,S,_=X.shape;z=ci.encode(p,X.reshape(-1,3));m=z.mean(0);C=(z-m).T@(z-m)/len(z);v=z.reshape(n,S,3);s2=float(S)
    if tgt==3:
        q=(v*v).sum((1,2));d=J.einsum('asi,bsi->ab',v,v);D=d;own=q
        c=J.einsum('asi,bsj->abij',v,v);cr=((c-c.transpose(0,1,3,2))**2).sum((2,3))/2
        # sum over the three generators of c^2 = |sum_s a_s x b_s|^2 / 2
        c2=cr/2
    else:
        q=(v*v).sum((1,2));d=J.einsum('asi,bsi->ab',v,v);h=v[:,:,:2];D=J.einsum('asi,bsi->ab',h,h)/2;own=(h*h).sum((1,2))/2
        c2=(J.einsum('as,bs->ab',v[:,:,0],v[:,:,1])-J.einsum('as,bs->ab',v[:,:,1],v[:,:,0]))**2/2
    K=J.exp((d-(q[:,None]+q)/2)/s2);br=((K*(D/s2-c2/s2**2)).sum()-own.sum()/s2)/n/(n-1)
    return 100*(3/tgt)*br+(m*m).sum()+((C-J.eye(3))**2).sum(),br
def get(law,n,g,dyn):
    X,Y,_,_=pairs(law,n,g);return np.stack([X,Y],1) if dyn else X[:,None]
def train(law,tgt,dyn,seed,steps):
    g=np.random.default_rng([21,seed,tgt,int(dyn),sum(map(ord,law))]);p=[[g.normal(size=(16,3))*.7,np.zeros((2,17))] for _ in range(6)]
    m=v=jax.tree.map(J.zeros_like,p);G=jax.jit(jax.grad(lambda p,x:loss(p,x,tgt)[0]))
    for t in range(1,steps+1):
        d=jax.tree.map(lambda *a:sum(a)/BATCHES,*[G(p,get(law,BATCH,g,dyn)) for _ in range(BATCHES)])
        r=.01*min(1,2*(1-t/steps)+.02);m=jax.tree.map(lambda a,b:.9*a+.1*b,m,d);v=jax.tree.map(lambda a,b:.999*a+.001*b*b,v,d)
        p=jax.tree.map(lambda q,a,b:q-r*(a/(1-.9**t))/(J.sqrt(b/(1-.999**t))+1e-8),p,m,v)
    return p
def job(a):
    law,tgt,dyn,seed,steps=a;t=time.time();p=train(*a);g=np.random.default_rng([22,seed]);X,Y,z,y=pairs(law,2000,g)
    e=lambda x:np.asarray(ci.encode(p,x));U=np.stack([e(X),e(Y)],1)
    st=discover_steps(U[:,:1],g);pr=discover_steps(U,g)
    return law,'so%d'%(3 if tgt==3 else 2),'dyn ' if dyn else 'none',seed,'states',st[0],'pairs',pr[0],[float(o[2]) for o in pr[3]],'aim %.4f'%float(loss(p,U*0+np.stack([X,Y],1),tgt)[1]),round(time.time()-t)
if __name__ == "__main__":
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    laws = sys.argv[2].split(",") if len(sys.argv) > 2 else list(TRUE)
    dyn = len(sys.argv) < 4
    with get_context("spawn").Pool(4) as P:
        for r in P.imap_unordered(job, [(l, t, dyn, s, steps) for l in laws for t in (3, 1) for s in range(4)]): print(*r, flush=True)
