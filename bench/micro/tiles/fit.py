import glob,math,itertools
def load(tag):
    R={}
    for f in glob.glob(f'sw2/{tag}.*.txt'):
        for l in open(f):
            a=l.split(); R[tuple(map(int,a[:3]))]=float(a[5])/float(a[6])
    return R
def fit(tags,NR):
    D=[load(t) for t in tags]; K0=[k for k in D[0] if k[0]>=3 and k[2]>=2]
    up=lambda w,n:(n+w-1)//w*w
    val={k:min(math.log(d[k]) for d in D) for k in K0}; avg={k:sum(math.log(d[k]) for d in D)/len(D) for k in K0}
    best=[]
    for a in (0,1,2,3,4,6,8):
     for b in (2,4,6,8,10,14,20,30,40):
      for c in (0,4,8,16,24,32):
       for e in (0,100,200,400,800):
        s=0;n=0;w=0
        for k in K0:
            M,K,N=k
            if 10*M*K*N > a*up(8,M)*K*up(NR,N) + b*K*up(NR,N) + c*M*up(NR,N) + e:
                n+=1; s+=avg[k]+ (3*val[k] if val[k]<-0.1 else 0); w=min(w,val[k])
        best.append((s,n,round(math.exp(w),2),a,b,c,e))
    best.sort(reverse=True); print(tags,len(K0),best[:6])
fit(('n','v3','zn'),8); fit(('nf',),16)
