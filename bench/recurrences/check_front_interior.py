"""Independent canonical-history oracle and exhaustive front-interval checks.
Run with Python only; no Blade, dotnet or native compiler is invoked.
"""
from itertools import product
from pathlib import Path

def wrap(n):
    return (n + (1 << 63)) % (1 << 64) - (1 << 63)

def dot(a, b):
    return sum(x*y for x,y in zip(a,b))

def check(name, widths, extra, deps, tau, point):
    rank = len(widths)
    inequalities = []
    for i,n in enumerate(widths):
        c = [0]*rank
        c[i] = 1
        inequalities += [(tuple(c), n-1), (tuple(-x for x in c), 0)]
    inequalities += extra
    def inside(x):
        return all(dot(c,x) <= k for c,k in inequalities)
    keys = [x for x in product(*(range(n) for n in widths)) if inside(x)]
    values = {}
    for x in keys:  # canonical prefix, independent of the front schedule
        total = 1
        for d,w in deps:
            y = tuple(a-b for a,b in zip(x,d))
            total += w*values.get(y,0) if y < x else 0
        values[x] = wrap(total)
    R = 1 + max(dot(tau,d) for d,_ in deps)
    ring = {}
    snapshot = None
    checked = 0
    for s in range(sum(a*(n-1) for a,n in zip(tau,widths))+1):
        for prefix in product(*(range(n) for n in widths[:-2])):
            def key(q):
                kept = prefix+(q,)
                return kept+(s-dot(tau[:-1],kept),)
            qs = [q for q in range(widths[-2]) if inside(key(q))]
            if not qs:
                continue
            L,H = min(qs),max(qs)
            assert qs == list(range(L,H+1))
            lo,hi,feasible = L,H,True
            for d,_ in deps:
                for c,k in inequalities:
                    # c.(x-d)<=k, substitute x_last=s-tau_kept.kept
                    A = c[-2]-c[-1]*tau[-2]
                    B = k+dot(c,d)-c[-1]*s
                    B -= sum((c[j]-c[-1]*tau[j])*v for j,v in enumerate(prefix))
                    if A > 0:
                        hi = min(hi,B//A)
                    elif A < 0:
                        lo = max(lo,-((-B)//A))  # ceil(B/A), also for negative A
                    else:
                        feasible &= B >= 0
            a = max(L,min(H+1,lo)) if feasible else L
            b = max(a,max(L,min(H+1,hi+1))) if feasible else L
            actual = [q for q in qs if all(inside(tuple(x-y for x,y in zip(key(q),d))) and tuple(x-y for x,y in zip(key(q),d)) < key(q) for d,_ in deps)]
            assert list(range(a,b)) == actual, (name,s,prefix,a,b,actual)
            for q in qs:
                x = key(q)
                total = 1
                for d,w in deps:
                    y = tuple(u-v for u,v in zip(x,d))
                    delta = dot(tau,d)
                    assert 0 < delta < R and s % R != (s-delta) % R
                    if a <= q < b or (inside(y) and y < x):
                        total += w*ring[((s-delta)%R,y[:-1])]
                value = wrap(total)
                assert value == values[x], (name,x,value,values[x])
                ring[(s%R,x[:-1])] = value
                checked += 1
        if s == dot(tau,point):
            snapshot = ring[(s%R,point[:-1])]
    assert snapshot == values[point]
    print(f'{name} = {snapshot}; checked {checked} cells')
    return snapshot

CASES = [
    ('box', (41,43), [], [((1,0),1),((0,1),1),((1,1),-1)], (1,1), (39,41)),
    ('early', (41,43), [], [((1,0),1),((0,1),1),((1,1),-1)], (1,1), (3,4)),
    ('band', (41,43), [((1,-1),12),((-1,1),12)], [((1,0),1),((0,1),1),((1,1),-1)], (1,1), (39,41)),
    ('triangle', (41,43), [((1,-1),0)], [((1,0),1),((0,1),1),((1,1),-1)], (1,1), (39,41)),
    ('slant', (41,43), [], [((1,-1),1),((0,1),1)], (2,1), (39,41)),
    ('wide_lag', (41,43), [], [((20,0),1),((0,1),1)], (1,1), (39,41)),
    ('volume', (9,17,19), [], [((0,1,0),1),((0,0,1),1),((1,-1,0),1),((1,0,-1),1)], (2,1,1), (8,16,18)),
]
if __name__ == '__main__':
    answers = {case[0]: check(*case) for case in CASES}
    # Hand check: inclusion/exclusion yields (i+1)*(j+1) over the full box.
    assert answers['box'] == 40*42 and answers['early'] == 4*5
    print('All interval, ring reuse, snapshot and canonical-value checks passed.')
