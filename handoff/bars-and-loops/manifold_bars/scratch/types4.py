from sat4 import *
from itertools import permutations
def cycle_types(N,lens):
    steps=[(i,d) for i in range(N) for d in (1,-1)]
    G=[(pi,sg) for pi in permutations(range(N)) for sg in product((1,-1),repeat=N)]
    seen=set(); out=[]
    def canon(c):
        best=None
        for pi,sg in G:
            x=[(pi[i],d*sg[i]) for i,d in c]
            n=len(x)
            for k in range(n):
                for y in (x[k:]+x[:k], (x[k:]+x[:k])[::-1]):
                    t=tuple(y)
                    if best is None or t<best: best=t
        return best
    for n in lens:
        # first step fixed (0,1)
        def rec(c):
            if len(c)==n:
                if c[-1][0]!=c[0][0]:
                    yield list(c)
                return
            for s in steps:
                if s in c or s[0]==c[-1][0]: continue
                yield from rec(c+[s])
        cands=[]
        for c in rec([(0,1)]):
            if len({x[0] for x in c})==len(c): continue   # no doubled bar
            t=tuple(c)
            if t in seen: continue
            k=canon(c)
            if k in seen: continue
            seen.add(k); out.append(list(k))
    return out
if __name__=='__main__':
    T=cycle_types(4,[5,6,7])
    import collections
    print(collections.Counter(len(c) for c in T))
    for n in (4,5):
        for c in T:
            any_=False; t=time.time()
            for p0 in product(range(n),repeat=4):
                ok=True
                for i,d in c:
                    if not 0<=p0[i]+d<n: ok=False
                if not ok: continue
                r=solve([n]*4,p0,c,verbose=False)
                if r:
                    P,R=r; cs=components(P); print('SAT',n,c,p0,len(P),[(len(x),euler(x)) for x in cs]); any_=True; break
            if not any_: print(n,c,'UNSAT',round(time.time()-t,1))
