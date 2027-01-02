# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys, itertools, time
from pysat.solvers import Solver
# draw the graph of the nonempty sets of size 1..3 of {0,1,2,3}: regions for sets, one cell for every edge
sets=[s for s in range(1,15)]
edges=[(s,s|1<<i) for s in sets for i in range(4) if not s>>i&1 and s|1<<i!=15]
def run(W,H,T,limit):
    cells=[(a,b) for b in range(H) for a in range(W)]; CS=set(cells)
    cnt=[0]; cl=[]
    def new(): cnt[0]+=1; return cnt[0]
    types=sets+edges; c={(h,t):new() for h in cells for t in types}
    nb={h:[g for g in ((h[0]+1,h[1]),(h[0]-1,h[1]),(h[0],h[1]+1),(h[0],h[1]-1)) if g in CS] for h in cells}
    def amo(v):
        p=None
        for x in v:
            s=new(); cl.append([-x,s])
            if p: cl.append([-p,s]); cl.append([-p,-x])
            p=s
    for h in cells: amo([c[h,t] for t in types])
    for e in edges:
        v=[c[h,e] for h in cells]; cl.append(v); amo(v)
        for h in cells:
            for s in e: cl.append([-c[h,e]]+[c[g,s] for g in nb[h]])
    for s in sets:
        root={h:new() for h in cells}; cl.append(list(root.values())); amo(list(root.values()))
        for h in cells: cl.append([-root[h],c[h,s]])
        r=root
        for t in range(T):
            n={h:new() for h in cells}
            for h in cells: cl.append([-n[h],c[h,s]]); cl.append([-n[h],r[h]]+[r[g] for g in nb[h]])
            r=n
        for h in cells: cl.append([-c[h,s],r[h]])
    S=Solver(name='cadical195',bootstrap_with=cl); t0=time.time(); ok=S.solve()
    print(W,H,T,ok,round(time.time()-t0,1)); sys.stdout.flush()
    if not ok: return None
    M=set(v for v in S.get_model() if v>0)
    name=lambda s:''.join('abcd'[i] for i in range(4) if s>>i&1)
    for b in range(H):
        print(' '.join((lambda t: '.' if t is None else (name(t) if isinstance(t,int) else name(t[0])+'-'+name(t[1])))(next((t for t in types if c[(a,b),t] in M),None)).ljust(7) for a in range(W)))
    return True
for W,H,T in [tuple(map(int,a.split('x'))) for a in sys.argv[1:]]: run(W,H,T,60)
