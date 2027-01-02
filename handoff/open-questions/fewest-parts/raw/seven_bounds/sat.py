import sys,time
from itertools import combinations, permutations
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def solve(v,f,H,force_outer=True):
    """H: dict (a,b)->row (a<b), row=signed incidences per colour in direction a->b"""
    pool=IDPool(); cl=[]
    X={}
    for t in combinations(range(v),3):
        for c in range(3):
            for o in (0,1): X[t,c,o]=pool.id((t,c,o))
        cl+=CardEnc.atmost([X[t,c,o] for c in range(3) for o in (0,1)],1,vpool=pool,encoding=EncType.pairwise).clauses
    inc={}
    for (t,c,o),x in X.items():
        a,b,d=t
        for (p,q) in ((a,b),(b,d),(d,a)):
            s=(p<q)==(o==0); e=(min(p,q),max(p,q))
            inc.setdefault((e,c,s),[]).append(x)
    for e in combinations(range(v),2):
        if e in H:
            for c in range(3):
                r=H[e][c]
                for s in (True,False):
                    k=max(0,r if s else -r); L=inc[e,c,s]
                    cl+=CardEnc.equals(L,k,vpool=pool,encoding=EncType.seqcounter).clauses if k else [[-x] for x in L]
        else:
            for s in (True,False):
                cl+=CardEnc.atmost([x for c in range(3) for x in inc[e,c,s]],1,vpool=pool,encoding=EncType.pairwise).clauses
                for c in range(3):
                    for x in inc[e,c,s]: cl.append([-x]+inc[e,c,not s])
    cl+=CardEnc.equals(list(X.values()),f,vpool=pool,encoding=EncType.seqcounter).clauses
    if force_outer:
        for u in range(v): cl.append([x for (t,c,o),x in X.items() if u in t])
    S=Cadical153(bootstrap_with=cl); ok=S.solve()
    if not ok: return None
    M=set(x for x in S.get_model() if x>0)
    return [(t if o==0 else (t[0],t[2],t[1]),c) for (t,c,o),x in X.items() if x in M]
def odd_torsion(tris):
    import sympy
    from sympy.matrices.normalforms import smith_normal_form
    E=sorted({tuple(sorted(e)) for t in tris for e in combinations(t,2)}); I={e:i for i,e in enumerate(E)}
    M=sympy.zeros(len(E),len(tris))
    for j,(a,b,c) in enumerate(tris):
        for p,q in ((a,b),(b,c),(c,a)): M[I[min(p,q),max(p,q)],j]+=1 if p<q else -1
    D=smith_normal_form(M,domain=sympy.ZZ)
    return len({x for e in E for x in e}),len(E),[abs(D[i,i]) for i in range(min(D.shape)) if abs(D[i,i])!=1]
P,Q,R,S=(2,-1,0),(0,2,-1),(-1,0,2),(-1,-1,-1)
neg=lambda r:tuple(-x for x in r)
def paths(direct,others):   # hubs 0,1, middles 2,3,4
    H={(0,1):direct}
    for m,r in zip((2,3,4),others): H[0,m]=r; H[1,m]=neg(r)
    return H
CASES={'S':paths(S,(P,Q,R)),'P':paths(P,(Q,R,S))}
def bouquet():
    # three triangles at 0: p on 012, q on 034, r on 056; PR, PQ^-2, PR^-1QR^-1, colours coefficients
    # boundaries: (P+R),(P-2Q),(P+Q-2R): find coefficients 1,2,4 by permuting
    return None
if __name__=="__main__":
    for v,f in [tuple(map(int,a.split(','))) for a in sys.argv[1:]]:
        for n,H in CASES.items():
            t=time.time(); r=solve(v,f,H)
            print(v,f,n,'SAT' if r else 'UNSAT',odd_torsion([t for t,c in r]) if r else '',round(time.time()-t,1),flush=True)
            if r: print(r)
