from itertools import combinations,product
from collections import Counter
import sys
def tracks(H,T):
    out=[]
    def rec(s):
        if len(s)%2==0 and s: out.append(tuple(s))
        if len(s)==T: return
        for x in range(1,H):
            if not s or (len(s)%2==1 and x<s[-1]) or (len(s)%2==0 and x>s[-1]): rec(s+[x])
    rec([]); return sorted(out,key=lambda t:(len(t),t))
def ex(t,H):
    w=[0]
    for x in list(t)+[H]:
        while w[-1]!=x: w.append(w[-1]+(1 if x>w[-1] else -1))
    return w
def dist(ts,H):
    U=[];D=[]
    for w in ts:
        n=len(w)
        U.append([[j for j in(i-1,i+1) if 0<=j<n and w[j]==w[i]+1] for i in range(n)])
        D.append([[j for j in(i-1,i+1) if 0<=j<n and w[j]==w[i]-1] for i in range(n)])
    s=(0,)*len(ts);g=tuple(len(w)-1 for w in ts)
    seen={s};lay=[s];d=0
    while lay:
        nx=[]
        for u in lay:
            if u==g: return d
            for M in(U,D):
                for v in product(*[M[k][u[k]] for k in range(len(ts))]):
                    if v not in seen: seen.add(v);nx.append(v)
        lay=nx;d+=1
for H,T,n in [(5,4,3),(5,4,4)]:
    C=[ex(t,H) for t in tracks(H,T)];memo={}
    for S in combinations(range(len(C)),n-1): memo[S]=dist([C[i] for i in S],H)
    hd=Counter();hg=Counter()
    for S in combinations(range(len(C)),n):
        d=dist([C[i] for i in S],H);g=d-max(memo[S[:k]+S[k+1:]] for k in range(n));hd[d]+=1;hg[g]+=1
    print(H,T,n,len(C),sum(hd.values()),sum(hd.values())-hg[0],max(hd),hd[max(hd)],max(hg),hg[max(hg)],flush=True)
