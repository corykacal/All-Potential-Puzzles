# independent of the walk: one SAT call for every profile multiset at six labels, each model checked
import sys,time
sys.path.insert(0,'.'); sys.path.insert(0,'lean')
from sat import solve,check
from math import comb
from itertools import combinations
def sols(n):
    W=comb(n,n//2); mand={r for r in range(1,n) if comb(n,r)==W}
    types=[t for k in range(n) for t in combinations(range(1,n),k) if mand<=set(t)]
    out=[]
    def rec(i,left,need,cur):
        if any(need[r]>left for r in need): return
        if i==len(types):
            if left==0 and not any(need.values()): out.append(dict(cur))
            return
        t=types[i]
        for r in need:
            if need[r] and not any(r in u for u in types[i:]): return
        for k in range(min([left]+[need[r] for r in t])+1):
            nd=dict(need)
            for r in t: nd[r]-=k
            rec(i+1,left-k,nd,cur+([(t,k)] if k else []))
    rec(0,W,{r:comb(n,r) for r in range(1,n)},[]); return out
S=sols(6); print(len(S),flush=True); part,parts=int(sys.argv[1]),int(sys.argv[2]); bad=0; c=0
for s in S[part::parts]:
    ch=solve(6,s); c+=1
    if ch is None: bad+=1; print('NO',s,flush=True)
    else: check(6,s,ch)
print('part',part,'checked',c,'unliftable',bad)
