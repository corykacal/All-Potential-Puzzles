from itertools import product
from collections import deque, Counter
T={'A':[4,1,4,1,4,3],'B':[3,2,3,2,3,2],'C':[3,1,4,1,3,1]}
SP={'A':[0,3,6,9,13,15,19],'B':[0,4,6,9,11,13,16],'C':[0,3,6,9,12,15,18]}
AP={'A':{1,4,9,14,17,21},'B':{0,2,4,6,8,11,21},'C':{2,7,10,12,14,16,18,21}}
def expand(t,H=5):
    w=[0]
    for x in t+[H]:
        while w[-1]!=x: w.append(w[-1]+(1 if x>w[-1] else -1))
    return w
W=[expand(T[k]) for k in 'ABC']
def nb(s):
    for d in product((1,-1),repeat=3):
        t=tuple(a+b for a,b in zip(s,d))
        if all(0<=x<len(w) for x,w in zip(t,W)) and len({W[i][t[i]]-W[i][s[i]] for i in range(3)})==1: yield t
def bfs(s):
    D={s:0};C={s:1};Q=deque([s])
    while Q:
        x=Q.popleft()
        for y in nb(x):
            if y not in D: D[y]=D[x]+1;C[y]=0;Q.append(y)
            if D[y]==D[x]+1: C[y]+=C[x]
    return D,C
s=(0,0,0);g=tuple(len(w)-1 for w in W)
D,C=bfs(s);E,K=bfs(g)
allt=[t for t in product(*[range(len(w)) for w in W]) if len({W[i][t[i]] for i in range(3)})==1]
print('states',len(allt),'reach',len(D),'edges',sum(len(list(nb(t))) for t in allt)//2,'release',D[g],C[g])
# heading intervals
def iv(k,i):
    w=expand(T[k]); leg=0; turn=[0]
    pos=[0]
    j=0;res=[]
    # leg index of each position
    b=[0]
    for x in T[k]+[5]: b.append(b[-1]+abs(x-(0 if len(b)==1 else (T[k]+[5])[len(b)-2])))
    legs=[l for l in range(7) if b[l]<=i<=b[l+1]]
    hs=[SP[k][l] for l in legs]; return min(hs),max(hs)
def ok(t,h): return all(iv(k,i)[0]<=x<=iv(k,i)[1] for k,i,x in zip('ABC',t,h))
S=[t for t in D if ok(t,(9,16,2))]; print('sighting states',S, [ (D[t],C[t],E[t],K[t],D[t]+E[t]) for t in S])
hist=Counter();best=[]
for b in range(24):
    for c in range(24):
        n=len(AP['A']&{(x-b)%24 for x in AP['B']}&{(x-c)%24 for x in AP['C']}); hist[n]+=1
        if n==5: best.append((b,c))
print(sorted(hist.items()),best)
rel=[t for t in allt if any(ok(t,((9+u)%24+24*0,(16+u)%24,(2+u)%24)) for u in range(24))]; print('relative',rel,[t in D for t in rel])
