# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# every way to give each position one setting of n plates so that neighbours differ in one plate and nothing else does
import sys,time; sys.path[:0]=[sys.argv[1]]
from itertools import combinations
from mini import *
from collections import deque
def embeddings(g,n,root):
    order=[root];par={root:None}
    for p in order:
        for q in sorted(g[p]):
            if q not in par: par[q]=p; order.append(q)
    at={}
    def go(i,used):
        if i==len(order): yield dict(at); return
        p=order[i]
        if i==0:
            at[p]=0; yield from go(1,0); del at[p]; return
        b=at[par[p]]
        for d in range(min(n,used+1)):
            x=b^(1<<d)
            if all((bin(x^y).count('1')==1)==(q in g[p]) and x!=y for q,y in at.items()):
                at[p]=x; yield from go(i+1,max(used,d+1)); del at[p]
    yield from go(0,0)
def closed(S,n):
    T=[sum(1<<i for i in c) for c in combinations(range(n),3)]
    return all(any(not any(s&m==x&m for s in S) for m in T) for x in range(1<<n) if x not in S)
if __name__=="__main__":
    which=sys.argv[2]; limit=float(sys.argv[3])
    b=BOXES[which](); g=b.graph
    if which=='slide22': g={p:q for p,q in g.items() if distance(g,b.start,lambda z:z==p) is not None}
    for n in range(3,9):
        t=time.time(); seen=set(); best=None; full=True
        for e in embeddings(g,n,b.start):
            if time.time()-t>limit: full=False; break
            k=frozenset(e.values())
            if k in seen: continue
            seen.add(k)
            if not closed(k,n): continue
            r=cover(k,n)
            m=len(r[0])
            if best is None or m<best[0]: best=(m,r[0],e)
        print(which,'plates',n,'codes',len(seen),'complete' if full else 'cut off','rods',best and best[0],round(time.time()-t,1),flush=True)
        if best: print('  ',show(best[1],'abcdefgh'),list(best[2].items())[:0],[best[2][p] for p in sorted(g)]); break
