# innermost loops in emitted text (main program part) that read through a row table with the loop's own index in a non-last position
import re,glob,sys,collections,os
tot=0; inner=0; hit=collections.OrderedDict(); progs=set()
for f in sorted(glob.glob('k/*.cpp')+glob.glob('c/*.cpp')):
    if '/c1_' in f: continue
    S=open(f).read().split('\n')
    st=next((i for i,l in enumerate(S) if '__blade_rr_at_exit' in l),0); en=next((i for i,l in enumerate(S) if '__blade_t1 = TIME' in l),len(S))
    r2=set()
    for l in S[st:en]:
        for m in re.finditer(r'Array<[^<>]+, ([2-9])>&? (\w+)',l): r2.add(m[2])
    L=[]
    for i in range(st,en):
        m=re.search(r'\bfor \((?:size_t|int64_t) (\w+) = ',S[i])
        if m: L.append((i,m[1],len(S[i])-len(S[i].lstrip())))
    for k,(i,v,ind) in enumerate(L):
        j=i+1
        while j<en and (len(S[j])-len(S[j].lstrip())>ind or not S[j].strip()): j+=1
        if j==i+1: j=i+2
        body=S[i+1:j]; tot+=1
        if any(re.search(r'\bfor \(',b) for b in body): continue
        inner+=1
        # aliases of v
        al={v}
        for b in body:
            m=re.match(r'\s*(?:const )?int64_t (\w+) = \(?(.*);',b)
            if m and any(re.search(rf'\b{a}\b',m[2]) for a in al): al.add(m[1])
        t='\n'.join(body); how=None
        for a in r2:
            for m in re.finditer(rf'\b{re.escape(a)}(?:\.data)?\[([^\[\]]*(?:\[[^\[\]]*\][^\[\]]*)*)\]\s*(\[|,)',t):
                if any(re.search(rf'\b{x}\b',m[1]) for x in al): how=(a,m[0][:90]); break
            if how: break
        if how: hit[(os.path.basename(f)[:-4],i+1)]=how; progs.add(f)
print('loops',tot,'innermost',inner,'innermost with a row-table load on the loop index',len(hit),'programs',len(progs),'of',len(glob.glob('k/*.cpp'))+len(glob.glob('c/*.cpp')))
for k,v in list(hit.items())[:int(sys.argv[1])]: print('  ',k,v)
