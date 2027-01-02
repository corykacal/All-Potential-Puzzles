"""Exact best uniform margin for p planes on one triangle with r rows."""
import sys, time
from fractions import Fraction as Fr
from itertools import combinations, permutations
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

def u(h,i): return 3+3*h+i%3
def setup(p):
    faces=[frozenset((0,1,2))]; non=[]
    for h in range(p):
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            faces+= [frozenset((i,j,u(h,k))),frozenset((i,u(h,i),u(h,j))),frozenset((i,u(h,i),u(h,k)))]
            non+= [frozenset((i,j,u(h,i))),frozenset((i,j,u(h,j))),frozenset((i,u(h,j),u(h,k)))]
        non.append(frozenset(u(h,i) for i in range(3)))
    for a,b in combinations(range(p),2):
        non+=[frozenset((u(a,i),u(b,k))) for i in range(3) for k in range(3)]
    return 3+3*p,faces,non

class LP:
    def __init__(s,p):
        s.p=p; s.n,s.F,s.N=setup(p); s.memo={}
        s.A=np.zeros((len(s.F),s.n+2))
        for a,f in enumerate(s.F):
            s.A[a,list(f)]=1; s.A[a,s.n]=-1; s.A[a,s.n+1]=1
    def solve(s,R):
        """exact (delta, weights, cap, lam, mu) for the set R of rejected nonfaces"""
        R=tuple(sorted(R))
        if R in s.memo: return s.memo[R]
        B=np.zeros((len(R),s.n+2))
        for a,x in enumerate(R):
            B[a,list(s.N[x])]=-1; B[a,s.n]=1; B[a,s.n+1]=1
        M=np.vstack([s.A,B]); c=np.zeros(s.n+2); c[-1]=-1
        r=linprog(c,A_ub=M,b_ub=np.zeros(len(M)),bounds=[(0,1)]*s.n+[(0,None),(0,None)],method='highs-ds')
        assert r.status==0,r.message
        q=lambda x: Fr(float(x)).limit_denominator(5000)
        w=[q(x) for x in r.x[:s.n]]
        d=-r.ineqlin.marginals
        lam=[q(x) for x in d[:len(s.F)]]; mu=[q(x) for x in d[len(s.F):]]
        val=s.check_primal(R,w)[0]; up=s.check_dual(R,lam,mu)
        assert val==up,(val,up,r.fun,R)
        s.memo[R]=(val,w,lam,mu); return s.memo[R]
    def check_primal(s,R,w):
        assert all(0<=x<=1 for x in w)
        hi=max(sum(w[i] for i in f) for f in s.F); lo=min((sum(w[i] for i in s.N[x]) for x in R),default=hi+2)
        return max(Fr(0),(lo-hi)/2),(lo+hi)/2
    def check_dual(s,R,lam,mu):
        assert min(lam+mu)>=0
        L,U=sum(lam),sum(mu)
        if L==0 or U==0: return Fr(1)
        g=[Fr(0)]*s.n
        for l,f in zip(lam,s.F):
            for i in f: g[i]-=l/L
        for m,x in zip(mu,R):
            for i in s.N[x]: g[i]+=m/U
        return sum(x for x in g if x>0)/2

def run(p,r,limit=10**9,verbose=True,start=Fr(0)):
    T=time.time(); lp=LP(p); N=lp.N; idx={x:a for a,x in enumerate(N)}
    maps=[]
    for s in permutations(range(3)):
        for t in permutations(range(p)):
            m=list(s)+[0]*(3*p)
            for h in range(p):
                for i in range(3): m[u(h,i)]=u(t[h],s[i])
            maps.append([idx[frozenset(m[i] for i in x)] for x in N])
    var=lambda x,j: x*r+j+1
    cuts={}
    best=start; sol=None
    def images(R): return {tuple(sorted(m[x] for x in R)) for m in maps}
    def shrink(R):
        R=list(R); d=lp.solve(R); R=[x for x,m in zip(sorted(R),d[3]) if m>0] or R
        for x in list(R):
            if len(R)>1:
                Q=[y for y in R if y!=x]
                if lp.solve(Q)[0]<=best: R=Q
        return tuple(sorted(R))
    def addcut(R,S):
        new=[]
        for I in images(R):
            if I not in cuts:
                cuts[I]=1; new.append(I)
        for I in new:
            for j in range(r): S.add_clause([-var(x,j) for x in I])
        return new
    def pairs():
        seen=set(); out=[]
        for a in range(len(N)):
            if lp.solve([a])[0]<=best: return None
        for a,b in combinations(range(len(N)),2):
            if (a,b) in seen: continue
            I=images((a,b)); seen|=I
            if (a,b) not in cuts and lp.solve([a,b])[0]<=best: out.append((a,b))
        return out
    def clique():
        import networkx as nx
        G=nx.Graph(); G.add_nodes_from(range(len(N))); G.add_edges_from(c for c in cuts if len(c)==2)
        bestc=[]
        t=time.time()
        for c in nx.find_cliques(G):
            if len(c)>len(bestc): bestc=c
            if time.time()-t>3: break
        return bestc
    its=0
    while True:
        # (re)build for the present threshold
        S=Solver(name='cadical153')
        for x in range(len(N)): S.add_clause([var(x,j) for j in range(r)])
        for I in cuts:
            for j in range(r): S.add_clause([-var(x,j) for x in I])
        ps=pairs()
        if ps is None: return best,sol,cuts,lp
        for c in ps: addcut(c,S)
        C=clique()
        if verbose: print(f'  p={p} r={r} best={best} cuts={len(cuts)} clique={len(C)} it={its} t={time.time()-T:.1f}',flush=True)
        if len(C)>r: return best,sol,cuts,lp
        for j,x in enumerate(C): S.add_clause([var(x,j)])
        while True:
            its+=1
            if time.time()-T>limit: print('  time out, best so far',best); return None,(best,sol),cuts,lp
            if not S.solve():
                if verbose: print(f'  optimal after {its} rounds, {len(cuts)} cuts, {time.time()-T:.1f}s')
                return best,sol,cuts,lp
            m=set(v for v in S.get_model() if v>0)
            rows=[[x for x in range(len(N)) if var(x,j) in m] for j in range(r)]
            vals=[lp.solve(R)[0] if R else Fr(1) for R in rows]
            if min(vals)>best:
                best=min(vals); sol=rows; break
            for R,v in zip(rows,vals):
                if v<=best: addcut(shrink(R),S)
        S.delete()
if __name__=='__main__':
    p,r=map(int,sys.argv[1:3]); lim=float(sys.argv[3]) if len(sys.argv)>3 else 1e9
    b,sol,cuts,lp=run(p,r,lim)
    print('RESULT',p,r,b)
    if b is None: b,sol=sol
    if sol:
        for R in sol:
            d=lp.solve(R); hi=lp.check_primal(R,d[1])
            print(d[0],'cap',hi[1],'w',' '.join(map(str,d[1])))
