"""Least distortion of the n-cycle in tree metrics, over ALL binary tree shapes (planar or not), by leaf insertion with LP pruning.
ratio = max side distance, subject to d_T(i,j) >= cyc(i,j), edge lengths >= 0. Zero lengths cover every non-binary shape."""
import sys, time, itertools
import numpy as np
from scipy.optimize import linprog
def cyc(n,i,j): return min((i-j)%n,(j-i)%n)
def lp(n,splits,leaves):
    # splits: list of frozensets (side not containing leaf 0)
    L=sorted(leaves); A=[];b=[]
    for i,j in itertools.combinations(L,2):
        row=[1.0 if (i in s)!=(j in s) else 0.0 for s in splits]; c=cyc(n,i,j)
        A.append([-x for x in row]+[0.0]); b.append(-c)
        A.append(row+[-float(c)]); b.append(0.0)    # d_T<=R*cyc for every pair present (implied by sides once all leaves are in)
    r=linprog([0.0]*len(splits)+[1.0],A_ub=np.array(A),b_ub=np.array(b),bounds=[(0,None)]*(len(splits)+1),method='highs')
    return r.fun
def insert(splits,x):
    """all ways to hang leaf x on an edge; tree = list of edge splits, each side without leaf 0"""
    for k,s in enumerate(splits):
        out=[]
        for m,t in enumerate(splits):
            if m==k: continue
            out.append(t|{x} if s<t else t)
        out+= [s, s|{x}, frozenset({x})]
        yield out
def run(n,bound=None,order=None):
    """bound: prune when LP >= bound-1e-7. returns (best found below bound or None, count LPs)"""
    order=order or spread(n); best=[float('inf')]; cnt=[0]; leaves0=order[:2]
    assert order[0]==0
    def rec(splits,k):
        if k==n:
            v=lp(n,splits,order); 
            if v<best[0]: best[0]=v
            return
        kids=[]
        for t in insert(splits,order[k]):
            v=lp(n,t,order[:k+1]); cnt[0]+=1
            lim=min(best[0],bound if bound is not None else 1e9)
            if v<lim-1e-7: kids.append((v,t))
        kids.sort(key=lambda z:z[0])
        for v,t in kids:
            lim=min(best[0],bound if bound is not None else 1e9)
            if v<lim-1e-7: 
                if k+1==n: best[0]=v
                else: rec(t,k+1)
    rec([frozenset({order[1]})],2)
    return best[0],cnt[0]
def spread(n):
    o=[0]; 
    while len(o)<n: o.append(max((x for x in range(n) if x not in o),key=lambda x:(min(cyc(n,x,y) for y in o),sum(cyc(n,x,y) for y in o))))
    return o
if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        t=time.time(); v,c=run(n); f=min(n//2,n/3+1); print(n,"opt over all trees",v,"formula",f,"LPs",c,"%.1fs"%(time.time()-t),"OK" if abs(v-f)<1e-6 else "DIFF",flush=True)
