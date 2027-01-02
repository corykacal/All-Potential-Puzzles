from core import *
from exp1 import revtypes
import sys
N=int(sys.argv[1]); loops=bool(int(sys.argv[2])); skip_idem=len(sys.argv)>3
T=[]
for n in range(1,N+1):
    t=sorted(revtypes(n,loops)); T+=t; print(n,len(t),flush=True)
T=[t for t in T if t!=UNIT]
idx={t:i for i,t in enumerate(T)}
prods=defaultdict(list)
for i,a in enumerate(T):
    for j in range(i,len(T)):
        prods[product(a,T[j])].append((i,j))
print("products",len(prods),flush=True)
# factorisations
memo={}
def fac(i,stack=()):
    if i in memo: return memo[i]
    res=set()
    for (a,b) in prods.get(T[i],[]):
        if a==i or b==i or a in stack or b in stack: 
            res.add(("IDEMP",)); continue
        for x in fac(a,stack+(i,)):
            for y in fac(b,stack+(i,)):
                res.add(tuple(sorted(x+y,key=str)))
    if not res: res={(i,)}
    memo[i]=res
    return res
bad=0; idem=0
primes=[i for i in range(len(T)) if fac(i)=={(i,)}]
bysize=defaultdict(lambda:[0,0])
for i,t in enumerate(T):
    bysize[len(t[0])][0]+=1; bysize[len(t[0])][1]+= fac(i)=={(i,)}
print("types, primes by size",dict(bysize))
shown=0
for k,v in sorted(prods.items(),key=lambda kv:len(kv[0][0])):
    S=set()
    for a,b in v:
        for x in fac(a):
            for y in fac(b): S.add(tuple(sorted(x+y,key=str)))
    if any("IDEMP" in s for s in S): idem+=1; continue
    if len(S)>1:
        bad+=1
        if shown<5:
            shown+=1; print("NONUNIQUE",k); 
            for s in S: print("   ",[T[q] for q in s])
print("bad",bad,"idem",idem)
