# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# rings 0..n-1 (shown), latch j for ring j+1 (j<n-1), flag j (j<n-3): rings 0..j+1 are out
from itertools import product
from collections import deque
def rules(n):
    R=[]
    X=lambda i:('x',i); A=lambda j:('a',j); F=lambda j:('f',j)
    clear=lambda j:(X(0),0) if j==0 else (F(j-1),1)
    for j in range(max(n-1,0)):
        R.append([(X(j+1),0),(A(j),1)])
        R.append([(A(j),0),(X(j+1),1),(X(j),1)])
    for j in range(max(n-2,0)):
        R.append([(A(j+1),0),(X(j+2),1),clear(j)])
    for j in range(max(n-3,0)):
        R.append([(F(j),0),(X(j+1),0)])
        R.append([(F(j),0),clear(j)])
    P=[X(i) for i in range(n)]+[A(j) for j in range(max(n-1,0))]+[F(j) for j in range(max(n-3,0))]
    return P,R
def run(n):
    P,R=rules(n); N=len(P); ix={p:i for i,p in enumerate(P)}
    C=[[(ix[p],v) for p,v in r] for r in R]
    ok=lambda s: all(any((s>>i&1)==v for i,v in c) for c in C)
    legal=[s for s in range(1<<N) if ok(s)]; L=set(legal)
    vis=(1<<n)-1
    # hidden components
    comp={}
    for s in legal:
        if s in comp: continue
        comp[s]=s; st=[s]
        while st:
            t=st.pop()
            for i in range(n,N):
                u=t^(1<<i)
                if u in L and u not in comp: comp[u]=s; st.append(u)
    reads={}
    for s in legal: reads.setdefault(s&vis,set()).add(comp[s])
    fib=all(len(v)==1 for v in reads.values()) and len(reads)==1<<n
    E=set()
    for s in legal:
        for i in range(n):
            u=s^(1<<i)
            if u in L: E.add((s&vis,i))
    ring=set((x,i) for x in range(1<<n) for i in range(n) if i==0 or (x>>(i-1)&1 and x&((1<<(i-1))-1)==0))
    def dist(src,goal,free):
        D={src:0}; q=deque([src])
        while q:
            s=q.popleft()
            if goal(s): return D[s]
            for i in range(N):
                u=s^(1<<i)
                if u in L:
                    w=0 if (i>=n and free) else 1
                    if u not in D or D[u]>D[s]+w:
                        D[u]=D[s]+w
                        (q.appendleft if w==0 else q.append)(u)
    d=dist(0,lambda s:s&vis==1<<(n-1),True)
    d2=dist(0,lambda s:s&vis==1<<(n-1),False)
    rest=(1<<(n-1))|((1<<(n+n-2)) if n>1 else 0)
    d3=dist(0,lambda s:s==rest,False)
    print(n,'plates',N,'rods',len(R),'parts',N+len(R),'8n-14=',8*n-14,'legal',len(legal),'fibres ok',fib,'moves=rings',E==ring,'shown',d,'2^n-1',2**n-1,'all plates',d2,d3)
for n in range(1,8): run(n)
