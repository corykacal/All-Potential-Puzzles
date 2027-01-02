# directed types, small: search for failures of unique factoring with dead ends / idle
from core import *
import sys
def dirtypes(n):
    out=set()
    rows=[[frozenset(j for j in range(n) if m>>j&1) for m in range(1<<n)]]*n
    for suc in itertools.product(rows[0],repeat=n):
        if len(reach(suc,0))<n: continue
        for g in range(1<<n):
            goal=[g>>i&1 for i in range(n)]
            c=canon(suc,goal,0)
            if len(c[0])==n: out.add(c)
    return out
def solvable(t): return dist(t) is not None
def deadends(t):
    s,g,r=t
    return any(dist((s,g,v)) is None for v in range(len(s)))
def idle(t): return any(v in s for v,s in enumerate(t[0]))
def idle_everywhere_somewhere(t):
    s,g,r=t
    return any(all(w in s[w] for w in reach(s,v)) for v in range(len(s)))
if __name__=="__main__":
    N=int(sys.argv[1]); mode=sys.argv[2]
    T=[]
    for n in range(1,N+1):
        t=sorted(x for x in dirtypes(n) if solvable(x)); 
        if mode=="nodead": t=[x for x in t if not deadends(x) and not idle_everywhere_somewhere(x)]
        if mode=="dead": t=[x for x in t if not idle(x)]
        if mode=="deadstop": t=[x for x in t if not idle(x) and all(not (x[1][v] and x[0][v]) for v in range(len(x[0])))]
        print(n,len(t),flush=True); T+=t
    T=[t for t in T if t!=UNIT]
    prods=defaultdict(list)
    for i,a in enumerate(T):
        for j in range(i,len(T)): prods[product(a,T[j])].append((i,j))
    memo={}
    def fac(i):
        if i in memo: return memo[i]
        memo[i]={(i,)}
        res=set()
        for a,b in prods.get(T[i],[]):
            if a==i or b==i: res.add(("IDEMP",i)); continue
            for x in fac(a):
                for y in fac(b): res.add(tuple(sorted(x+y,key=str)))
        memo[i]=res or {(i,)}
        return memo[i]
    bad=0; shown=0
    for k,v in sorted(prods.items(),key=lambda kv:len(kv[0][0])):
        S=set()
        for a,b in v:
            for x in fac(a):
                for y in fac(b): S.add(tuple(sorted(x+y,key=str)))
        if len(S)>1 or any("IDEMP" in s for s in S):
            bad+=1
            if shown<6:
                shown+=1; print("NONUNIQUE",k)
                for s in sorted(S,key=str)[:4]: print("   ",[T[q] if q!="IDEMP" else q for q in s])
    print("products",len(prods),"bad",bad,"composite small",sum(1 for i in range(len(T)) if fac(i)!={(i,)}))
