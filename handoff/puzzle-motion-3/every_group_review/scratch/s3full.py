# smallest hosts of complete tables, by brute force over pairs of permutations; the definition only
import itertools, sys, time
from math import gcd
sys.path.insert(0,'.')
from own_links import comp, inv, close, q8, sym, cyc
def order(p):
    e=tuple(range(len(p))); q=p; n=1
    while q!=e: q=comp(q,p); n+=1
    return n
def lcm(a,b): return a*b//gcd(a,b)
def partitions(n,k=1):
    if n==0: yield ()
    for i in range(k,n+1):
        for r in partitions(n-i,i): yield (i,)+r
def rep(parts):
    p=[]
    for k in parts:
        i=len(p); p+= [*range(i+1,i+k)]+[i]
    return tuple(p)
t0=time.time()
for N in (3,4,5,6):
    e=tuple(range(N)); best=None; hits=0
    for parts in partitions(N):
        X=rep(parts)
        for Y in itertools.permutations(range(N)):
            Z=inv(comp(X,Y)); L=lcm(lcm(order(X),order(Y)),order(Z))
            where={}; a=b=c=e
            for t in range(L):
                d=comp(comp(a,b),c)
                where.setdefault(d,t)
                a=comp(a,X); b=comp(b,Y); c=comp(c,Z)
            inv2=[d for d in where if d!=e and comp(d,d)==e]
            for i,s in enumerate(inv2):
                for r in inv2[i+1:]:
                    sr=comp(s,r)
                    if comp(comp(sr,sr),sr)==e:
                        g=close([s,r])
                        if all(u in where for u in g):
                            hits+=1; v=sorted(where[u] for u in g)
                            if best is None or v[-1]<best[0][-1]: best=(v,X,Y,{u:where[u] for u in g})
    print('S3 on',N,'slots:',hits,best,round(time.time()-t0,1),flush=True)
