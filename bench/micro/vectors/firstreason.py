# the reason g++ gives at the FIRST vector mode it tries, for loops with a literal length >= 16 or a run-time length, main program part only
import subprocess,re,sys,os,collections
C=collections.Counter(); P=collections.defaultdict(set); ex=collections.defaultdict(list)
for n in sys.argv[1:]:
    d=f'dump/{n}'; os.makedirs(d,exist_ok=True)
    subprocess.run(f'g++ -std=c++17 -O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv -fopenmp -fdump-tree-vect-details={os.getcwd()}/{d}/v -S -o /dev/null c/{n}.cpp 2>/dev/null',shell=True)
    S=open(f'c/{n}.cpp').read().split('\n'); end=next((i for i,l in enumerate(S) if '__blade_t1 = TIME' in l),len(S)); st=next((i for i,l in enumerate(S) if '__blade_rr_at_exit' in l),0)
    cur=None; first={}; ok=set()
    for l in open(f'{d}/v',errors='replace'):
        m=re.search(rf'{re.escape(n)}\.cpp:(\d+):\d+: note:\s+=====? ?analyze_loop_nest|Analyzing loop at .*?{re.escape(n)}\.cpp:(\d+)',l)
        if m: cur=int(m[1] or m[2]); continue
        if cur and 'loop vectorized' in l: ok.add(cur)
        if cur and cur not in first and 'missed:' in l and re.search(r'not vectorized|failed:|bad data|unsupported|clobbers|not suitable|not supported',l): first[cur]=re.sub(r'^\S+ missed:\s*','',l.strip())
    for ln,r in first.items():
        if ln in ok or not st<ln<=end: continue
        t=re.search(r'< (?:static_cast<int64_t>\()?(\d+)(?:LL)?',S[ln-1])
        if t and int(t[1])<16: continue
        k=re.sub(r'(stmt|memory|call)[: ].*',r'\1',r); k=re.sub(r'\d+','N',k)[:80]
        C[k]+=1; P[k].add(n); ex[k].append((n[:32],ln,r[:110]))
for k,v in C.most_common(14):
    print(v,len(P[k]),k)
    for e in ex[k][:3]: print('     ',*e)
