#!/usr/bin/env python3
"""measure.py build [-blcf] <item>...  item.blade (b: C++ lane, l: LLVM lane), item.cpp (c: g++ 16.2, clang 18),
                                    item.f90 (f: gfortran 16.2, ifx) into $OUT
measure.py time [-n N] <item>...    alternates the programs of each item, one table row an item

Every program times its own kernel. In the C++ lane the clock is started, in the emitted text, before the
first binding named by the program's `// KERNEL:` line. The LLVM lane has no such place: its number (~) is the
whole run less the C++ lane's input part. Ratios are to the fastest C or Fortran program. Every printed value
is compared across all the programs of an item (1e-9)."""
import sys,os,re,subprocess,statistics
H=os.path.dirname(os.path.abspath(__file__)); O=os.environ.get('OUT',H+'/out'); os.makedirs(O,exist_ok=True)
SUBS=('relational','linalg','transforms','ad','rng')
def P(it,ext):
    """the file of an item: in one of the subject folders, by its name"""
    for d in SUBS:
        p=f'{H}/{d}/{it}{ext}'
        if os.path.exists(p): return p
    return f'{H}/{it}{ext}'
B=os.environ.get('PERF_BLADE',os.path.abspath(H+'/../../../bin/Release/net10.0/Blade')); TAG=os.environ.get('TAG','')
def sh(c,env=None):
    e=dict(os.environ); e.update(env or {}); p=subprocess.run(c,shell=True,env=e,capture_output=True,text=True); return p.returncode,p.stdout+p.stderr
CF='-O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -fopenmp-simd -I'+H   # the shared headers (ci.h, la.h, radix.h, rngc.h) are beside this script
INC=O+'/inc'
RP='-Wl,-rpath,/home/user/perf/tc/gnu/lib'
def build(it,which):
    src=P(it,'.blade'); t=open(src).read()
    kern=re.search(r'// KERNEL: (\S+)',t).group(1); pr=re.search(r'// PRINT: (\S+)',t).group(1)
    lib=(re.search(r'// ENV: (.*)',t) or [None,''])[1]; env=dict(x.split('=') for x in lib.split())
    if 'b' in which:
        os.makedirs(f'{O}/{it}{TAG}.d',exist_ok=True); cpp=f'{O}/{it}{TAG}.d/{it}.cpp'
        r,o=sh(f'{B} emit {src} --print {pr} --print-form test -o {cpp}',env)
        if r: print(it,'EMIT FAIL',o[:1500]); return
        s=open(cpp).read(); i=s.index('int main'); 
        m=re.compile(r'\n[^\n;/{}]*[ &*](?:'+kern+r')(__\w+)?( =|\{|;|_extents|\()').search(s,i)
        j=m.start(); s=s[:j]+'\n auto __kt0=std::chrono::steady_clock::now();'+s[j:]
        s=s.replace('auto __blade_t1','std::cout<<"KERNEL "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-__kt0).count()<<std::endl; auto __blade_t1',1)
        open(cpp,'w').write(s)
        fl=os.environ.get('XF','')
        la=' -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -lopenblas -llapacke' if env.get('BLADE_BLAS')=='1' else ''
        r,o=sh(f'g++ -std=c++17 -O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv -fopenmp {fl} {cpp} -o {O}/{it}{TAG}.bc{la}')
        if r: print(it,'GPP FAIL',o[:1500])
    if 'l' in which:
        r,o=sh(f'{B} compile {src} --print {pr} --print-form test -o {O}/{it}{TAG}.bl',{**env,'BLADE_LLVM':'1','BLADE_LLVM_CLANG':'/usr/bin/clang'})
        m=re.search('refused: (.*)',o)
        if m: print(it,'LLVM',m.group(1)[:200]); sh(f'rm -f {O}/{it}{TAG}.bl')
        elif r: print(it,'LLVM FAIL',o[:600])
    if 'c' in which and os.path.exists(P(it,'.cpp')):
        cl=(re.search(r'// LIBS: (.*)',open(P(it,'.cpp')).read()) or [None,''])[1].replace('$INC',INC)
        r,o=sh(f'/home/user/perf/tc/gnu/bin/g++ {CF} {P(it,".cpp")} -o {O}/{it}.g16 {RP} {cl}'); 
        if r: print(it,'G16',o[:1500])
        r,o=sh(f'clang++ {CF} {P(it,".cpp")} -o {O}/{it}.cl {cl}'); 
        if r: print(it,'CL',o[:800])
    if 'f' in which and os.path.exists(P(it,'.f90')):
        r,o=sh(f'cd {O} && PATH=/home/user/perf/tc/fbin:$PATH gfortran -O3 -march=native -fopenmp-simd -ffree-line-length-none {P(it,".f90")} -o {O}/{it}.gf {RP}')
        if r: print(it,'GF',o[:800])
        r,o=sh(f'cd {O} && PATH=/home/user/perf/tc/fbin:$PATH ifx -O3 -xHost -qopenmp-simd -heap-arrays {P(it,".f90")} -o {O}/{it}.ifx -Wl,-rpath,/home/user/perf/tc/intel/lib')
        if r: print(it,'IFX',o[:800])
def run(p):
    r=subprocess.run(p,capture_output=True,text=True); o=r.stdout
    k=re.search(r'KERNEL\s+([\d.e+-]+)',o); w=re.search(r'completed in ([\d.e+-]+)',o)
    vals=re.findall(r'^(\w+) = (.*)$',o,re.M)
    return (float(k.group(1)) if k else None, float(w.group(1)) if w else None, vals, r.returncode, r.stderr[-200:])
def time(it,n):
    arms=[a for a in (f'{TAG}.bc',f'{TAG}.bl','.bc','.bl','.g16','.cl','.gf','.ifx') if os.path.exists(f'{O}/{it}{a}')]; arms=list(dict.fromkeys(arms))
    ks={a:[] for a in arms}; ws={a:[] for a in arms}; v={}
    for r in range(n+1):
        for a in (arms if r%2==0 else arms[::-1]):
            k,w,vals,rc,err=run(f'{O}/{it}{a}')
            if rc: print(it,a,'rc',rc,err)
            v[a]=vals
            if r: ks[a].append(k); ws[a].append(w)
    med=statistics.median
    base=min(med([x for x in ks[a]]) for a in arms if a in('.g16','.cl','.gf','.ifx')) if any(a in('.g16','.cl','.gf','.ifx') for a in arms) else 1
    inp=None
    for a in arms:
        if a.endswith('.bc'): inp=med(ws[a])-med(ks[a])
    out=[]
    for a in arms:
        if a.endswith('.bl'): m=med(ws[a])-inp; out.append(f'{a[-2:] if not TAG else a}~{m*1e3:.2f}ms({m/base:.2f}x)')
        else: m=med(ks[a]); out.append(f'{a}:{m*1e3:.2f}ms({m/base:.2f}x)[{100*(max(ks[a])-min(ks[a]))/m:.0f}%]')
    print(f'{it:10s}',' '.join(out),flush=True)
    ref=None
    for a in arms:
        for i,(nm,x) in enumerate(v[a]):
            pass
    names=[x[0] for x in v[arms[0]]]
    for nm in names:
        c=[]
        for a in arms:
            d=dict(v[a]); c.append(d.get(nm,'-').strip()[:40])
        try:
            f=[float(x) for x in c if x!='-']; ok=max(f)-min(f)<=1e-9*max(1e-300,max(abs(q) for q in f))
        except: ok=False
        print('     ',nm,c[0] if ok else 'MISMATCH '+str(dict(zip(arms,c))),flush=True)
a=sys.argv[1:]
if a[0]=='build':
    w='blcf'
    if a[1].startswith('-'): w=a[1][1:]; a=a[1:]
    for it in a[1:]: build(it,w)
else:
    n=5
    if a[1]=='-n': n=int(a[2]); a=a[2:]
    for it in a[1:]:
        try: time(it,n)
        except Exception as e: print(it,'ERR',e)
