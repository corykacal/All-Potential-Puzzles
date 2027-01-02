from night import *
from itertools import permutations
from collections import Counter
def scripts(n,k):
    a=(0,)*n; b=(0,)*(n-1)+(2,)
    D={a:0};F=[a];P={a:[]}
    while b not in D:
        G=[]
        for s in F:
            for t,c in nb(s,k):
                if t not in D: D[t]=D[s]+1;G.append(t);P[t]=[]
                if D[t]==D[s]+1:P[t].append((s,c))
        F=G
    memo={}
    def rec(t):
        if t in memo: return memo[t]
        memo[t]=[()] if not P[t] else [x+(c,) for s,c in P[t] for x in rec(s)]
        return memo[t]
    return rec(b)
def comps(S,w):
    p=list(range(len(S)))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]];x=p[x]
        return x
    L=len(S[0])
    for i in range(L-w+1):
        d={}
        for j,s in enumerate(S):
            key=hash((s[:i],s[i+w:]))
            if key in d: p[f(j)]=f(d[key])
            else: d[key]=j
    return sorted(Counter(f(j) for j in range(len(S))).values())
for n,k in [(5,2),(6,2),(6,3),(7,3),(8,3),(9,3),(9,4),(10,4),(11,4),(11,5),(12,5)]:
    Z=Zs(n,k)[n]
    if Z>120000: print(n,k,'too many',Z); continue
    S=scripts(n,k); assert len(S)==Z==len(set(S))
    t=min(n-2*k,2*k-4); pred=0 if n<=2*k else 2 if t<2 else t+2
    w=0
    res=[]
    while True:
        c=comps(S,w) if w else [1]*len(S)
        res.append((w,c if len(c)<9 else len(c)))
        if len(c)==1: break
        w+=1
    print(n,k,Z,'pred',pred,'got',w,res); assert w==pred
# five tile
st=tuple({'L':0,'C':1,'R':2}[c] for c in 'LLRCRC'); 
def run(s,o,k=3):
    for i in o:
        s=s[:i-1]+(s[i-1]+1,)+s[i:]
        if s[i-1]>2 or not legal(s,k): return None
    return s
ok=[o for o in set(permutations((6,4,1,1,2))) if run(st,o)==(2,1,2,2,2,2)]
print(ok)
