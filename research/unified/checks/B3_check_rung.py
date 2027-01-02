"""Exact rational check of the inequality model of one active rung (NOTE.md, section 3).
Every constraint is a bound on one slider or on a difference of two, affine in the handle coordinate s on each
elementary interval, so legality is a system of difference constraints, tested by Bellman-Ford over Fractions.
Checks, in both directions and after every possible turn back: one and only one sign pattern continues, the far seat is f(q)
(or f^-1(q)), and blocked states stop exactly at their stop line."""
from fractions import Fraction as F
import random, sys
EPS = F(1,16); TOL = 2*EPS        # largest slack the geometry may leave (spec eps plus seam eps)
INF = F(50)
def clip(v): return max(F(0), min(F(1), v))

class Rung:
    def __init__(R, n, f, r, tm, tp, w):
        """f dict on range(n); tm[q] stop depth for q not in dom (from left); tp[q] for q not in im (from right)."""
        R.n,R.f,R.r,R.w = n,f,r,F(w); R.O = sorted(set(r))
        dom=set(f); im=set(f.values()); inv={v:k for k,v in f.items()}
        R.E=[('d',q) for q in sorted(dom)]+[('-',q) for q in range(n) if q not in dom]+[('+',q) for q in range(n) if q not in im]
        R.src={e:(e[1] if e[0]!='+' else None) for e in R.E}
        R.tgt={e:(f[e[1]] if e[0]=='d' else e[1] if e[0]=='+' else None) for e in R.E}
        taus=sorted({F(0),R.w}|{F(tm[q]) for q in tm}|{R.w-F(tp[q]) for q in tp}); R.taus=taus
        pos=F(12); R.stop={}; R.gaps=[]
        for j,t in enumerate(taus):
            R.gaps.append((pos,pos+2)); R.stop[t]=pos+1; pos+=2
            if j+1<len(taus): pos+=taus[j+1]-t
        R.T=pos+12
        R.stopL={e:R.stop[F(tm[e[1]])] for e in R.E if e[0]=='-'}         # '+' sign forbidden for s>stop
        R.stopR={e:R.stop[R.w-F(tp[e[1]])] for e in R.E if e[0]=='+'}     # '+' sign forbidden for s<stop
        half=[F(0),F(1),F(2),F(3),F(4),F(5),F(11,2),F(6),F(7),F(8),F(9),F(19,2),F(21,2),F(11),F(12)]
        R.bp=sorted(set(half)|{R.T-h for h in half}|set(R.stop.values())|{x for g in R.gaps for x in g})
        R.X=[(k,i) for k in('x','X') for i in range(n)]; R.Y=[(k,e) for k in('y','Y') for e in R.E]; R.D=[('d',o) for o in R.O]
        R.V=R.X+R.Y+R.D
    def held(R,mid):
        h=min(mid,R.T-mid); H=[]
        if h<9: H+=R.X
        if h<2: H+=R.D
        if h>8: H+=R.Y
        return H
    def cons(R,mid,s):
        """constraints valid on the elementary interval containing mid, evaluated at s in its closure:
        bounds {v:(lo,hi)} and list (u,v,k): u-v<=k"""
        left = mid < R.T/2; h=s if left else R.T-s; hm=mid if left else R.T-mid
        B={}; C=[]
        mX=1-clip(h-F(19,2)); mY=clip(h-6); mD=1-clip(h-3)
        for v in R.X: B[v]=(-mX-TOL,mX+TOL)
        for v in R.D: B[v]=(-mD-TOL,mD+TOL)
        end=R.src if left else R.tgt
        for e in R.E:
            lo,hi=-mY-TOL,mY+TOL
            forb = end[e] is None and hm<12
            if e in R.stopL and mid>R.stopL[e]: forb=True
            if e in R.stopR and mid<R.stopR[e]: forb=True
            B[('y',e)]=(lo,-mY+TOL) if forb else (lo,hi)
            B[('Y',e)]=(mY-TOL,hi) if forb else (lo,hi)
        if 1<hm<5:
            om=clip(h-3)
            for o in R.O:
                for i in range(R.n):
                    if R.r[i]==o: C.append((('x',i),('d',o),om+TOL))
                    else: C.append((('d',o),('X',i),om+TOL))
        if F(11,2)<hm<11:
            om=max(1-clip(h-6),clip(h-F(19,2)))
            for e in R.E:
                if end[e] is not None:
                    for a,b in((('x',end[e]),('y',e)),(('X',end[e]),('Y',e))):
                        C+= [(a,b,om+TOL),(b,a,om+TOL)]
        return B,C
    def feasible(R,sys_list,signs):
        d={v:F(0) for v in R.V}; E=[]; lo={};hi={}
        for B,C in sys_list:
            for v,(l,u) in B.items(): lo[v]=max(lo.get(v,-INF),l); hi[v]=min(hi.get(v,INF),u)
            E+=C
        for v,sg in signs.items():
            if sg>0: lo[v]=max(lo[v],1-TOL)
            else: hi[v]=min(hi[v],-1+TOL)
        x=dict(hi)                      # greatest solution by descending iteration
        for _ in range(len(R.V)+2):
            ch=False
            for a,b,k in E:
                if x[a]>x[b]+k: x[a]=x[b]+k; ch=True
            if any(x[v]<lo[v] for v in R.V): return False
            if not ch: return True
        return False
    def step(R,i,sg,j):
        """patterns on interval j reachable from pattern sg on neighbouring interval i"""
        bi=(R.bp[i]+R.bp[i+1])/2; bj=(R.bp[j]+R.bp[j+1])/2; b=R.bp[max(i,j)]
        S=[R.cons(bi,b),R.cons(bj,b)]; H=R.held(bj)
        if not R.feasible(S,sg): return []
        new=[v for v in H if v not in sg]; pats=[dict(sg)]
        for v in new:
            pats=[{**p,v:t} for p in pats for t in(1,-1) if R.feasible(S,{**p,v:t})]
        return [{v:p[v] for v in H} for p in pats]
    def seat(R,q):
        s={('x',i):1 if i==q else -1 for i in range(R.n)}; s.update({('X',i):-s[('x',i)] for i in range(R.n)})
        s.update({('d',o):1 if R.r[q]==o else -1 for o in R.O}); return s
    def explore(R,q,start):
        m=len(R.bp)-1; i0=0 if start=='L' else m-1
        seen={i0:R.seat(q)}; todo=[i0]
        while todo:
            i=todo.pop()
            for j in(i-1,i+1):
                if 0<=j<m:
                    P=R.step(i,seen[i],j); assert len(P)<=1,('branch',i,j)
                    if P:
                        if j in seen: assert seen[j]==P[0]
                        else: seen[j]=P[0]; todo.append(j)
                        # feasible on the whole interval: both ends, by convexity
                        md=(R.bp[j]+R.bp[j+1])/2
                        for e in(R.bp[j],R.bp[j+1]): assert R.feasible([R.cons(md,e)],seen[j])
        return seen
    def check(R):
        inv={v:k for k,v in R.f.items()}; m=len(R.bp)-1
        for q in range(R.n):
            L=R.explore(q,'L')
            if q in R.f: assert set(L)==set(range(m)) and L[m-1]==R.seat(R.f[q])
            else: assert R.bp[max(L)+1]==R.stopL[('-',q)] and min(L)==0
            K=R.explore(q,'R')
            if q in inv: assert set(K)==set(range(m)) and K[0]==R.seat(inv[q])
            else: assert R.bp[min(K)]==R.stopR[('+',q)] and max(K)==m-1

def rand(n,rng):
    k=rng.randint(0,n); d=rng.sample(range(n),k); im=rng.sample(range(n),k); f=dict(zip(d,im)); w=rng.randint(1,3)
    ch=[F(j,2) for j in range(2*w+1)]
    return Rung(n,f,[rng.randint(0,1) for _ in range(n)],{q:rng.choice(ch) for q in range(n) if q not in d},
                {q:rng.choice(ch) for q in range(n) if q not in im},w)
if __name__=='__main__':
    from itertools import permutations,combinations
    c=0
    for n in(1,2):
        for k in range(n+1):
            for d in combinations(range(n),k):
                for im in permutations(range(n),k):
                    for r in ([0]*n,list(range(n))):
                        for t1 in(0,1,2):
                            for t2 in(0,1,2):
                                f=dict(zip(d,im)); Rung(n,f,r,{q:t1 for q in range(n) if q not in f},{q:t2 for q in range(n) if q not in im},2).check(); c+=1
    print('exhaustive n<=2, uniform stops 0,1,2 of w=2:',c)
    rng=random.Random(1); 
    for _ in range(int(sys.argv[1]) if len(sys.argv)>1 else 40): rand(3,rng).check()
    for _ in range(8): rand(4,rng).check()
    print('random n=3, n=4 passed')
