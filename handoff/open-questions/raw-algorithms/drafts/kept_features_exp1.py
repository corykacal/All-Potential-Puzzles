from core import *
import sys
# all minimal types of connected reversible puzzles with n classes (loops allowed = idle)
def revtypes(n, loops=True):
    out=set()
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    for mask in range(1<<len(pairs)):
        adj=[set() for _ in range(n)]
        for k,(i,j) in enumerate(pairs):
            if mask>>k&1: adj[i].add(j); adj[j].add(i)
        if len(reach(adj,0))<n: continue
        for lm in range(1<<n if loops else 1):
            A=[a|({i} if lm>>i&1 else set()) for i,a in enumerate(adj)]
            for g in range(1,n+1):
                goal=[1 if i<g else 0 for i in range(n)]
                c=canon(A,goal,0)
                if len(c[0])==n:
                    for r in range(n): out.add(canon(A,goal,r))
    return out
if __name__=="__main__":
    loops=int(sys.argv[2]); N=int(sys.argv[1])
    T=[]
    for n in range(1,N+1):
        t=sorted(revtypes(n,bool(loops))); print(n,len(t)); T+=t
    T=[t for t in T if t!=UNIT]
    prods=defaultdict(list)
    for i,a in enumerate(T):
        for b in T[i:]:
            prods[product(a,b)].append((a,b))
    coll={k:v for k,v in prods.items() if len(v)>1}
    print("types",len(T),"products",len(prods),"collisions",len(coll))
    small=set(T)
    comp={k for k in prods if k in small}
    print("composite among small",len(comp),[sum(1 for k in comp if len(k[0])==n) for n in range(1,N+1)])
    ex=sorted(coll.items(),key=lambda kv:len(kv[0][0]))
    for k,v in ex[:6]: 
        print("PROD",k)
        for p in v[:4]: print("   ",p)
    import pickle; pickle.dump((T,dict(prods)),open(f"rev{N}_{loops}.pkl","wb"))
