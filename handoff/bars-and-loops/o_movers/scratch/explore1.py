import sys, time, random
sys.path.insert(0,'/home/user/swarm/o_movers/lab')
from fractions import Fraction as F
from one_body import *

def lines_of(U): return [(a,c) for S in U for a,c in S]
def exact_cover(U, outside_test, extra=()):
    L=set()
    for a,c in lines_of(U)+list(extra):
        k=a[0] if a[0]!=0 else a[1]
        L.add((a[0]/k,a[1]/k,c/k))
    L=list(L); xs=set()
    for i in range(len(L)):
        if L[i][1]==0: xs.add(L[i][2])
        for j in range(i):
            a,b=L[i],L[j]; D=a[0]*b[1]-a[1]*b[0]
            if D!=0: xs.add((a[2]*b[1]-a[1]*b[2])/D)
    xs=sorted(xs); X=[xs[0]-1]+[v for p,q in zip(xs,xs[1:]) for v in (p,(p+q)/2)]+[xs[-1],xs[-1]+1]
    n=0
    for x in X:
        ys=sorted({(c-a*x)/b for a,b,c in L if b!=0})
        Y=[ys[0]-1]+[v for p,q in zip(ys,ys[1:]) for v in (p,(p+q)/2)]+[ys[-1],ys[-1]+1]
        for y in Y:
            n+=1
            hit=any(a[0]*x+a[1]*y>c for a,c in []) or any(all(a[0]*x+a[1]*y>c for a,c in S) for S in U)
            if hit!=outside_test((x,y)): return False,(x,y,hit)
    return True,n

def test(gens,words):
    n,sets=subsets(gens,words); P=plan(n,sets)
    t=time.time(); fs=fields(P)
    print('ears',P.n,'pages',P.m+1,'fields',len(fs),'sets',P.sets[:6],time.time()-t)
    for f in fs:
        assert all(dot(a,f.escape)>=0 for a,c in f.ineqs),f
        assert any(f.escape)
    return P,fs
for g,w in [(1,[(1,1)]),(1,[()]),(2,[(1,2,-1,-2)])]:
    P,fs=test(g,w)
P,fs=test(1,[(1,1)])
t=time.time()
ex=[((F(0),F(1)),F(0))]
print(exact_cover(outside(P,set(range(P.n))),lambda X:not any(in_disc(P._replace(sets=[tuple(range(P.n))]),0,X) for _ in [0])),time.time()-t)
