"""Search for the smallest machine of a given kind that plays a given puzzle (lazy SAT, final answer rechecked by core.reach_table).
kinds: which clauses may be used. 'free' none; 'B' blockers; 'R' rods of any length (monotone); 'R2','R3' ; 'BR2' all 2-clauses; 'BR3' all 3-clauses"""
import sys,itertools,time
from itertools import combinations
from pysat.solvers import Cadical153 as Solver
from core import *
def clauses(kind,n):
    C=[]
    if kind=='free': return C
    if 'B' in kind and kind!='BR2' and kind!='BR3': C+=[((i,0),(j,0)) for i in range(n) for j in range(i,n)]
    if kind in('R2','R3','BR2r'): C+=[((i,1),(j,1)) for i in range(n) for j in range(i,n)]
    if kind=='R3': C+=[tuple((i,1) for i in t) for t in combinations(range(n),3)]
    if kind in('BR2','BR3'):
        L=[(i,b) for i in range(n) for b in(0,1)]
        C+=[(x,) for x in L]+[(x,y) for x,y in combinations(L,2) if x[0]!=y[0]]
        if kind=='BR3': C+=[t for t in combinations(L,3) if len({x[0] for x in t})==3]
    return C
def find(Z,kind,n,latch,limit=60,symm=True):
    """Z: dict position -> set of successors. latch: pieces 0 (latch) and 1 (button)."""
    pos=sorted(Z); N=1<<n; t0=time.time()
    sol=Solver(); nv=0
    def var():
        nonlocal nv; nv+=1; return nv
    C=clauses(kind,n); use=[var() for _ in C]
    leg=[var() for _ in range(N)]; lab=[{p:var() for p in pos} for _ in range(N)]
    for s in range(N):
        viol=[k for k,c in enumerate(C) if not any((s>>i&1)==b for i,b in c)]
        for k in viol: sol.add_clause([-use[k],-leg[s]])
        sol.add_clause([leg[s]]+[use[k] for k in viol])
        sol.add_clause([-leg[s]]+list(lab[s].values()))
        for p in pos: sol.add_clause([-lab[s][p],leg[s]])
        for p,q in combinations(pos,2): sol.add_clause([-lab[s][p],-lab[s][q]])
    allowed=[]
    for s in range(N):
        for i in range(n):
            t=s^(1<<i)
            if latch and i==0 and s&1 and not s&2: continue
            allowed.append((s,t))
    out=[[] for _ in range(N)]; inn=[[] for _ in range(N)]
    for s,t in allowed: out[s].append(t); inn[t].append(s)
    bad=[(p,q) for p in pos for q in pos if p!=q and q not in Z[p]]
    for s,t in allowed:
        for p,q in bad: sol.add_clause([-lab[s][p],-lab[t][q]])
    for p in pos:
        sol.add_clause([lab[s][p] for s in range(N)])
        for q in Z[p]:
            ev=[]
            for s,t in allowed:
                e=var(); sol.add_clause([-e,lab[s][p]]); sol.add_clause([-e,lab[t][q]]); ev.append(e)
            sol.add_clause(ev)
    it=0
    while True:
        if time.time()-t0>limit: return 'time',it
        if not sol.solve(): return None,it
        it+=1
        M=sol.get_model(); T=set(v for v in M if v>0)
        f={}
        for s in range(N):
            if leg[s] in T: f[s]=next(p for p in pos if lab[s][p] in T)
        added=False
        for p in pos:
            F=[s for s in f if f[s]==p]; Fs=set(F)
            def comp(a,nb):
                seen={a}; st=[a]
                while st:
                    x=st.pop()
                    for y in nb[x]:
                        if y in Fs and y not in seen: seen.add(y); st.append(y)
                return seen
            todo=set(F); done=set()
            for a in F:
                if a in done: continue
                K=comp(a,out)
                if len(K)<len(F):
                    t=min(Fs-K); bd={y for x in K for y in out[x] if y not in K}
                    sol.add_clause([-lab[x][p] for x in K]+[-lab[t][p]]+[lab[y][p] for y in bd]); added=True
                    # all other targets as well
                    for t in list(Fs-K)[:8]: sol.add_clause([-lab[x][p] for x in K]+[-lab[t][p]]+[lab[y][p] for y in bd])
                K2=comp(a,inn)
                if len(K2)<len(F):
                    t=min(Fs-K2); bd={y for x in K2 for y in inn[x] if y not in K2}
                    sol.add_clause([-lab[x][p] for x in K2]+[-lab[t][p]]+[lab[y][p] for y in bd]); added=True
                done|=K
        if not added:
            R=[C[k] for k in range(len(C)) if use[k] in T]
            S=legal_states(n,R)
            assert set(S)==set(f)
            step=latch_step(S,0,1,n) if latch else (lambda s:[s^(1<<i) for i in range(n) if s^(1<<i) in f])
            ok=reach_table(S,step,f,Z,None,pos); assert ok[0],ok
            return (n,R,f),it
def least(Z,kind,latch,nmax,limit=60):
    for n in range(2 if latch else 0,nmax+1):
        r,it=find(Z,kind,n,latch,limit)
        if r=='time': return ('time',n)
        if r: return r
    return None
