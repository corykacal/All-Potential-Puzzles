# first coordinate: even projective period, all of Q8 at even addresses; second coordinate has odd period coprime to it
import sys
from math import gcd
from q8 import *
def lcm(a,b): return a//gcd(a,b)*b
def proj(n): return n//2 if n%2==0 else n
def find(p,avoid):
    ot=order_traces(p); ot[2]=p; 
    out=[]
    for x,n in ot.items():
        for z,m in ot.items():
            if x==z: continue
            pn,pm=proj(n),proj(m)
            T=pn*pm//gcd(pn,pm)*p
            if T%2 or any(T%q==0 for q in avoid): continue
            Z=(0,p-1,1,z); Y=(1,(x-z)%p,0,1); X=invm(mulm(Y,Z,p),p)
            # all even t in [0,2T)
            X2,Y2,Z2=mulm(X,X,p),mulm(Y,Y,p),mulm(Z,Z,p)
            A=B=C=(1,0,0,1); d={}
            for s in range(T):
                g=mulm(mulm(A,B,p),C,p)
                if (g[0]+g[3])%p==0: d.setdefault(g,2*s)
                A,B,C=mulm(A,X2,p),mulm(B,Y2,p),mulm(C,Z2,p)
            full=mulm(mulm(powm(X,T,p),powm(Y,T,p),p),powm(Z,T,p),p)
            if full!=(p-1,0,0,p-1): continue
            L=[g for g in d]
            for i in range(len(L)):
                for j in range(i+1,len(L)):
                    g,h=L[i],L[j]
                    k=mulm(g,h,p)
                    if (k[0]+k[3])%p==0 and k in d:
                        neg=lambda q: tuple(-e%p for e in q)
                        if neg(g) in d and neg(h) in d and neg(k) in d:
                            return (p,x,z,pn,pm,T,g,h,k,d[g],d[h],d[k])
    return None
for p in (7,11,19,23,31,43,47,59,67,71):
    for avoid in ((3,),(7,),(5,)):
        r=find(p,avoid)
        if r: print('avoid',avoid,r,flush=True)
