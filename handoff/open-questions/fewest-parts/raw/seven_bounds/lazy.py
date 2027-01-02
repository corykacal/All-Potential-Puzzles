"""SAT recheck: lazily forbid patches that are not the whole of a colour."""
import sat,sys,time
from itertools import permutations,combinations
from pysat.solvers import Cadical153
from collections import Counter
grab={}
class Keep:
    def __init__(s,bootstrap_with): grab['cl']=bootstrap_with
    def solve(s): return False
v,f=map(int,sys.argv[1:])
for n,H in sat.CASES.items():
    sat.Cadical153=Keep; 
    import types
    # rebuild id map identically
    ids={}; k=0
    sat.solve(v,f,H,False); cl=grab['cl']
    from pysat.formula import IDPool
    from pysat.card import CardEnc,EncType
    # ids: atmost pairwise allocates no aux so triangle vars are 1.. in order
    for t in combinations(range(v),3):
        for c in range(3):
            for o in (0,1): k+=1; ids[k]=(t,c,o)
    inv={x:i for i,x in ids.items()}
    S=Cadical153(bootstrap_with=cl); cuts=0; t0=time.time()
    while S.solve():
        M=[ids[x] for x in S.get_model() if x>0 and x in ids]
        par=list(range(len(M)))
        def fd(i):
            while par[i]!=i: i=par[i]
            return i
        by={}
        for i,(t,c,o) in enumerate(M):
            for e in combinations(t,2):
                if e not in H:
                    if e in by: par[fd(i)]=fd(by[e])
                    by[e]=i
        comp={}
        for i,x in enumerate(M): comp.setdefault(fd(i),[]).append(x)
        if len(comp)==3: print(n,'FOUND',M); break
        col=Counter(K[0][1] for K in comp.values())
        for K in comp.values():
            c=K[0][1]
            if col[c]==1: continue
            # boundary equals whole colour?
            b=Counter()
            for (x,y,z),_,o in K:
                for p,q in ((x,y),(y,z),(z,x)):
                    s=1 if o==0 else -1
                    b[min(p,q),max(p,q)]+=s*(1 if p<q else -1)
            if all(b[e]==r[c] for e,r in H.items()): continue
            closed=not any(b.values()); im=set()
            for q in permutations(range(5,v)):
                m=list(range(5))+list(q); L=[]
                for t,_,o in K:
                    w=[m[a] for a in t]; s=sorted(w); sg=sum(w[i]>w[j] for i in range(3) for j in range(i))%2
                    L.append((tuple(s),o^sg))
                im.add(frozenset(L)); 
                if closed: im.add(frozenset((t,1-o) for t,o in L))
            for L in im:
                for cc in (range(3) if closed else [c]):
                    S.add_clause([-inv[t,cc,o] for t,o in L]); cuts+=1
    else: print(n,v,f,'UNSAT cuts',cuts,round(time.time()-t0,1))
    sys.stdout.flush()
