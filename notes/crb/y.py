# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys,random,time; sys.path[:0]=[sys.argv[1]]
from itertools import combinations
import numpy as np
from mini import *
n=int(sys.argv[2]); random.seed(1); t=time.time(); best=None; tried=ok=0; seen=set()
def closed(S):  # is S exactly cut out by its 3-literal implicates?
    return all(any(not any(s&m==x&m for s in S) for m in T) for x in range(1<<n) if x not in S)
T=[sum(1<<i for i in c) for c in combinations(range(n),3)]
def dfs(path):
    if len(path)==12: return path if bin(path[-1]^path[0]).count('1')==1 else None
    o=list(range(n)); random.shuffle(o)
    for i in o:
        q=path[-1]^(1<<i)
        if q in path: continue
        if any(bin(q^p).count('1')==1 for k,p in enumerate(path[:-1]) if not(k==0 and len(path)==11)): continue
        r=dfs(path+[q])
        if r: return r
    return None
while time.time()-t<40:
    c=dfs([0]); 
    if not c: continue
    k=tuple(sorted(c))
    if k in seen: continue
    seen.add(k); tried+=1
    if not closed(set(c)): continue
    ok+=1
    r=cover(sorted(c),n)
    if best is None or len(r[0])<best: best=len(r[0]); print(n,best,c,show(r[0],'abcdefgh') if 0 else r[0],flush=True)
print('done',n,tried,ok,best)
