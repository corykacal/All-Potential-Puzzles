# find small unsat core: which vertices' link conditions are needed
from sat4 import *
from pysat.solvers import Solver
def build2(sizes):
    N=len(sizes); cnt=[0]
    def new(): cnt[0]+=1; return cnt[0]
    cl=[]; R={}
    for i,j in combinations(range(N),2):
        for a in range(sizes[i]):
            for b in range(sizes[j]): R[i,j,a,b]=new()
    L={}; pts=list(product(*[range(s) for s in sizes]))
    for p in pts:
        v=new(); L[p]=v; lits=[R[i,j,p[i],p[j]] for i,j in combinations(range(N),2)]
        for l in lits: cl.append([-v,l])
        cl.append([v]+[-l for l in lits])
    def shift(p,i,d):
        q=list(p); q[i]+=d
        return tuple(q) if 0<=q[i]<sizes[i] else None
    sel={}
    for p in pts:
        sel[p]=new()
    def legal(p): return L[p]
    # squares
    S={}
    for p in pts:
        for i,j in combinations(range(N),2):
            q=shift(p,i,1); r=shift(p,j,1)
            if q is None or r is None: continue
            s=shift(q,j,1); v=new(); S[p,i,j]=v
            for c in (p,q,r,s): cl.append([-v,L[c]])
            cl.append([v]+[-L[c] for c in (p,q,r,s)])
    def sq(p,i,di,j,dj):
        if i>j: i,di,j,dj=j,dj,i,di
        q=p
        if di==-1: q=shift(q,i,-1)
        if q is None: return None
        if dj==-1: q=shift(q,j,-1)
        if q is None: return None
        return S.get((q,i,j))
    for p in pts:
        for i in range(N):
            for d in (1,-1):
                q=shift(p,i,d)
                if q is None: continue
                nb=[]
                for j in range(N):
                    if j==i: continue
                    for dd in (1,-1):
                        s=sq(p,i,d,j,dd)
                        if s is not None: nb.append(s)
                for T in combinations(nb,3): cl.append([-sel[p]]+[-a for a in T])
                pre=[-sel[p],-L[p],-L[q]]
                if len(nb)<2: cl.append(pre); continue
                for T in combinations(nb,len(nb)-1): cl.append(pre+list(T))
        es=[L[shift(p,i,d)] for i in range(N) for d in (1,-1) if shift(p,i,d)]
        cl.append([-sel[p],-L[p]]+es)
    return dict(cl=cl,L=L,S=S,R=R,sel=sel,sq=sq,pts=pts)
def core(sizes,p0,steps,name='cadical153'):
    B=build2(sizes); s=Solver(name='glucose4',bootstrap_with=B['cl'])
    k=len(steps)
    for a in range(k):
        i,d=steps[a]; j,dd=steps[(a+1)%k]; v=B['sq'](p0,i,d,j,dd); s.add_clause([v])
    act=[B['sel'][p] for p in B['pts']]
    assert not s.solve(assumptions=act)
    c=s.get_core()
    # minimise
    c=list(c); inv={v:p for p,v in B['sel'].items()}
    i=0
    while i<len(c):
        t=c[:i]+c[i+1:]
        if not s.solve(assumptions=t):
            cc=set(s.get_core()); c=[x for x in t if x in cc]; i=0 if len(c)<len(t) else i
        else: i+=1
    return [inv[x] for x in c]
if __name__=='__main__':
    K5=[(0,1),(1,1),(0,-1),(2,1),(3,1)]
    for sizes,p0 in (([5]*4,(2,2,2,2)),([7]*4,(3,3,3,3))):
        c=core(sizes,p0,K5)
        print(sizes,p0,len(c),[tuple(a-b for a,b in zip(p,p0)) for p in c])
