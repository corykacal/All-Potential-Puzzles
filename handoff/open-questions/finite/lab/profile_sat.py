import sys,time
from itertools import combinations
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
def solve(n,prof,name='cadical153'):
    """prof: dict rank tuple -> count (rank n ignored). Returns chains or None."""
    m=n//2; L=[[sum(1<<i for i in c) for c in combinations(range(n),r)] for r in range(n+1)]
    top=0; cl=[]
    def new():
        nonlocal top; top+=1; return top
    P=[p for p in prof if prof[p]]
    lab={(x,p):new() for x in L[m] for p in P}
    def amo(l,exact=False,at=1):
        nonlocal top
        e=(CardEnc.equals if exact else CardEnc.atmost)(lits=l,bound=at,top_id=top,encoding=EncType.seqcounter)
        top=max(top,e.nv); cl.extend(e.clauses)
    for x in L[m]: amo([lab[x,p] for p in P],True)
    for p in P: amo([lab[x,p] for x in L[m]],True,prof[p])
    use={}
    for r in range(1,n):
        if r==m: continue
        for x in L[m]:
            for a in L[r]:
                if a&x==(a if r<m else x): use[x,r,a]=new()
        for a in L[r]: amo([use[x,r,a] for x in L[m] if (x,r,a) in use],True)
        for x in L[m]:
            l=[use[x,r,a] for a in L[r] if (x,r,a) in use]; amo(l)
            for p in P:
                if r in p: cl.append([-lab[x,p]]+l)
                else: cl.extend([-lab[x,p],-u] for u in l)
    for x in L[m]:
        for r in range(1,n):
            for s in range(r+1,n):
                if r==m or s==m or (r<m)!=(s<m): continue
                for a in L[r]:
                    if (x,r,a) in use:
                        for b in L[s]:
                            if (x,s,b) in use and a&b!=a: cl.append([-use[x,r,a],-use[x,s,b]])
    with Solver(name=name,bootstrap_with=cl) as S:
        if not S.solve(): return None
        M=set(v for v in S.get_model() if v>0)
    out=[]
    for x in L[m]:
        c=[x]+[a for (y,r,a),v in use.items() if y==x and v in M]
        out.append(tuple(sorted(c,key=lambda z:bin(z).count('1'))))
    return out
def check(n,prof,ch):
    from collections import Counter
    assert sorted(z for c in ch for z in c)==list(range(1,2**n-1))
    assert all(a&b==a and a!=b for c in ch for a,b in zip(c,c[1:]))
    got=Counter(tuple(bin(z).count('1') for z in c) for c in ch)
    assert got==Counter({p:k for p,k in prof.items() if k}),(got,prof)
if __name__=='__main__':
    for prof in [{(2,3,4):14,(1,3,5):4,(1,2,3,5):1,(1,3,4,5):1},{(2,3,4):14,(1,3,5):5,(1,2,3,4,5):1}]:
        t=time.time(); c=solve(6,prof); print(c is not None,time.time()-t)
        if c: check(6,prof,c); print(c)
