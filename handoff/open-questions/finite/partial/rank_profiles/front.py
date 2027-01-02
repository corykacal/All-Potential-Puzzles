import sys
from math import comb
from itertools import combinations
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix
def profs(n,tmax,P):
    """all rank sets containing the mandatory middle, at most tmax ranks, product<=P"""
    mand=sorted({n//2,(n+1)//2}); out=[]
    def rec(last,pr,cur,seen):
        if seen==len(mand): out.append((tuple(cur),pr))
        if len(cur)==tmax: return
        for r in range(last+1,n+1):
            if seen<len(mand) and r>mand[seen]: break
            p=pr*(1+r-last)
            if p>P: continue
            rec(r,p,cur+[r],seen+(seen<len(mand) and r==mand[seen]))
    rec(0,1,[],0); return [p for p,_ in out]
def maximal(ps):
    S=set(ps); n=max(max(p) for p in ps); res=[]
    for p in ps:
        if not any(tuple(sorted(p+(r,))) in S for r in range(1,n+1) if r not in p): res.append(p)
    return res
def cost(n,ps,seed):
    from math import exp
    m=n//2; g=np.random.default_rng(seed); c=[]
    for p in ps:
        v=0
        for a,b in zip(p,p[1:]):
            d=comb(b,a) if b<=m else comb(n-a,b-a) if a>=m else 9
            v+=exp(-d)
        c.append(v*(1+.3*g.random())+1e-4*g.random())
    return np.array(c)
def lp(n,tmax,P,integral=False,seed=None):
    ps=maximal(profs(n,tmax,P)); W=comb(n,n//2)
    A=np.zeros((n,len(ps)))
    for j,p in enumerate(ps):
        for r in p: A[r-1,j]=1
    b=np.array([comb(n,r) for r in range(1,n+1)],float)
    # minimise number of chains covering demand (>=)
    if not integral:
        R=linprog(np.ones(len(ps)),A_ub=-A,b_ub=-b,method='highs'); return (R.fun-W if R.status==0 else 1e18),R,ps
    c=cost(n,ps,seed)
    R=milp(c,constraints=[LinearConstraint(csc_matrix(A),b,np.inf),LinearConstraint(np.ones((1,len(ps))),W,W)],integrality=np.ones(len(ps)),bounds=Bounds(0,W),options=dict(time_limit=120,mip_rel_gap=.5))
    return R,ps
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        W=comb(n,n//2); T=2**n-1; k0=1+-(-T//W); last=None
        for k in range(k0,k0+4):
            lo,hi=n,4**9
            f=lambda Q: lp(n,k-1,Q+1)[0]<=1e-6
            # products restrict values; binary search
            if last is not None and not f(last-1): print(n,k,'same',last); continue
            hi=last if last else 2000
            while not f(hi): hi*=2
            while lo<hi:
                mid=(lo+hi)//2
                if f(mid): hi=mid
                else: lo=mid+1
            ex,R,ps=lp(n,k-1,lo); last=lo
            g=lp(n,k-1,lo+1)
            print(n,'W',W,'k',k,'Q',lo,'excess at Q-1',ex,'slack at Q',g[0],len(g[2]),flush=True)
