import subprocess,collections,re,sys
b,p,s=sys.argv[1:4]
pcs=[l.strip() for l in open(p)]; u=sorted(set(pcs)); T=len(pcs)
i=subprocess.run(['addr2line','-i','-a','-e',b]+u,capture_output=True,text=True).stdout
ch={}; cur=None
for l in i.split('\n'):
    if l.startswith('0x'): cur=int(l,16); ch[cur]=[]
    elif cur is not None and l: ch[cur].append(re.sub(r' \(disc.*','',l.split('/')[-1]))
src=open(s).read().split('\n'); nm=s.split('/')[-1]; L=collections.Counter()
for q in pcs:
    c=ch.get(int(q,16),['?']); m=[x for x in c if x.startswith(nm+':') and x.split(':')[1].isdigit()]
    L[int(m[-1].split(':')[1]) if m else c[0]]+=1
print('samples',T)
for k,v in L.most_common(40): print(f'{100*v/T:5.1f}% {k} {src[k-1].strip()[:170] if isinstance(k,int) else ""}')
