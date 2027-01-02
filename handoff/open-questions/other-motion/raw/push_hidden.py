from limited_push import *
import time,random
def star2(Z):
    n=len(Z); ow=one_way(Z)
    for p in range(n):
        for q in range(n):
            if ow[p]>>q&1 and Z[q] & ~(Z[p]|1<<p): return False
    return True
def star1(Z):
    n=len(Z)
    for S in range(1,1<<n):
        ok=False
        for c in range(n):
            if S>>c&1:
                D=(Z[c]|1<<c)&S
                if all(not (D>>d&1) or not Z[d]&S&~D for d in range(n)): ok=True;break
        if not ok: return False
    return True
t=time.time()
# laminar graphs on w wells, unlabeled-ish: via track in order, ranks
def track(w):
    found=set()
    for humps in product(range(w+1),repeat=w-1):
        for E in product(range(w),repeat=w):
            found.add(read(w,lambda p,q: max(humps[min(p,q):max(p,q)])<=E[p]))
    return found
def looks_all(w,n): return [f for f in product(range(n),repeat=w) if set(f)==set(range(n))]
G={w:track(w) for w in (3,4,5)}
print({w:len(g) for w,g in G.items()},time.time()-t)
for n in (3,4):
    F=set()
    conj={Z for Z in puzzles(n) if star1(Z) and star2(Z)}
    for w in range(n,6):
        ls=looks_all(w,n)
        for g in G[w]:
            for l in ls:
                Z=is_puzzle(g,l,n)
                if Z is not None: F.add(Z)
        print(n,w,len(F),"conj",len(conj),"F in conj",F<=conj,time.time()-t,flush=True)
    miss=conj-F
    print(len(miss), list(miss)[:5])
