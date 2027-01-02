# lock layouts, and two-solution frame boards
from itertools import product,combinations
from night import *
def bfsA(n,allowed,start,goal):
    def ok(s):
        C=frozenset(i+1 for i in range(n) if s[i]==1)
        return C in allowed and legal(s,n)
    D={start:0};C={start:1};F=[start];P={start:[]}
    while F and goal not in D:
        G=[]
        for s in F:
            for i in range(n):
                for d in(1,-1):
                    v=s[i]+d
                    if 0<=v<=2:
                        t=s[:i]+(v,)+s[i+1:]
                        if t not in D:
                            if not ok(t): continue
                            D[t]=D[s]+1;C[t]=0;P[t]=[];G.append(t)
                        if D[t]==D[s]+1: C[t]+=C[s];P[t].append((s,(i+1)*d))
        F=G
    return D.get(goal),C.get(goal),P
for lab in product('AB',repeat=5):
    lab=('A',)+lab
    if lab.count('A')!=3: continue
    al={frozenset()}|{frozenset([i]) for i in range(1,7)}|{frozenset((i,j)) for i in range(1,7) for j in range(i+1,7) if lab[i-1]!=lab[j-1]}
    d,c,_=bfsA(6,al,(0,)*6,(0,)*5+(2,)); print(''.join(lab),d,c)
def down(groups,n):
    al={frozenset()}|{frozenset([i]) for i in range(1,n+1)}
    for g in groups:
        for k in range(len(g)+1): al|={frozenset(c) for c in combinations(g,k)}
    return al
def scripts(P,t):
    if not P[t]: return [()]
    return [x+(c,) for s,c in P[t] for x in scripts(P,s)]
import sys; sys.setrecursionlimit(10000)
for p in(3,4,5):
    n=p+6;M=2**(p+1)
    al=down([(p,p+4,n),(p+1,p+3,n),(p+2,p+4),(p-1,p+1)],n)
    d,c,P=bfsA(n,al,(0,)*n,(0,)*(n-1)+(2,))
    a,b=scripts(P,(0,)*(n-1)+(2,)); diff=[i for i in range(d) if a[i]!=b[i]]
    print(n,d,23*M+34,c,diff[-1]-diff[0]+1,2*M+8)
# ten rows with fixed inventory for p=3
n=10;p=3
al=down([(3,7,9),(4,6,9),(5,7),(2,4)],n)
d,c,P=bfsA(n,al,(0,)*n,(0,)*(n-1)+(2,)); S=scripts(P,(0,)*(n-1)+(2,))
from collections import Counter
for a,b in combinations(S,2):
    diff=[i for i in range(d) if a[i]!=b[i]]; print(d,c,Counter(a)==Counter(b),diff[-1]-diff[0]+1)
# largest edit by any two-key table
