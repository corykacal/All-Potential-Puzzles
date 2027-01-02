"""long plays: full enumeration of small machines, pieces of boxes, witnesses machine, cell lists"""
from pr import *
import random
from collections import deque
random.seed(1)
def dist(adj,P,s):
    d={s:0};q=deque([s])
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y in P and y not in d: d[y]=d[x]+1;q.append(y)
    return d
def grid(k):  # k tuple
    V=list(product(*map(range,k)));adj={v:[v[:i]+(v[i]+e,)+v[i+1:] for i in range(len(k)) for e in(-1,1) if 0<=v[i]+e<k[i]] for v in V}
    return V,adj
def pieces(adj,S):
    S=set(S);c=0
    while S:
        st=[S.pop()];c+=1
        while st:
            for y in adj[st.pop()]:
                if y in S: S.discard(y);st.append(y)
    return c
def boxes(k):
    return product(*[[s for r in range(k_+1) for s in combinations(range(k_),r)] for k_ in k])
# two bars: every set of legal pairs
for k in(1,2,3,4):
    V,adj=grid((k,k));D=0;pc=0
    B=[b for b in boxes((k,k)) if any(len(x)<k for x in b)] if k<4 else []
    for m in range(1<<k*k):
        P={V[i] for i in range(k*k) if m>>i&1};left=set(P)
        while left:
            s=next(iter(left));M_=set(dist(adj,P,s));left-=M_
            if k<4 or len(M_)>10: D=max(D,max(max(dist(adj,P,x).values()) for x in M_))
            for b in B: pc=max(pc,pieces(adj,[p for p in M_ if p[0] in b[0] and p[1] in b[1]]))
    print('two bars, places',k,'longest',D,'pieces of a limited box',pc,flush=True)
# random machines n 1..5, k 2..5: bounds
mx={};px={}
for _ in range(6000):
    n=random.randint(1,4);k=random.randint(2,5 if n<4 else 3);V,adj=grid((k,)*n);pr_=random.uniform(0,.5)
    bad={(i,j,a,b) for i,j in combinations(range(n),2) for a in range(k) for b in range(k) if random.random()<pr_}
    P={v for v in V if not any((i,j,v[i],v[j]) in bad for i,j in combinations(range(n),2))}
    left=set(P)
    while left:
        s=next(iter(left));d=dist(adj,P,s);M_=set(d);left-=M_
        e=max(dist(adj,P,max(d,key=d.get)).values());mx[n,k]=max(mx.get((n,k),0),e)
        for _ in range(3):
            b=[set(a for a in range(k) if random.random()<.6) for _ in range(n)]
            if random.random()<.3: b=[set(range(0,k,2))]*n
            if all(len(x)==k for x in b): continue
            c=pieces(adj,[p for p in M_ if all(p[i] in b[i] for i in range(n))]);px[n,k]=max(px.get((n,k),0),c)
for (n,k),e in sorted(mx.items()): assert (e<=3*(k*(k-1))**(n/2) if k>2 else e<=n) and px[n,k]<=(k-1)**n
print('random machines within bounds',sorted(mx.items()),sorted(px.items()))
# witnesses machine, flood from rules
for n in range(2,9):
    w=max(0,n-2);s=(0,)*(n+w);g=(0,)*(n-1)+(2,)+(0,)*w
    def legal(p):
        b,u=p[:n],p[n:]
        for t in range(1,w+1):
            if u[t-1] and (b[t-1]!=0 or t>1 and not u[t-2]): return False
        for i in range(2,n+1):
            if b[i-1]==1 and (b[i-2]!=2 or i>2 and not u[i-3]): return False
        return True
    d={s:0};q=deque([s])
    while q and g not in d:
        x=q.popleft()
        for i in range(n+w):
            for e in(-1,1):
                a=x[i]+e
                if 0<=a<(3 if i<n else 2):
                    y=x[:i]+(a,)+x[i+1:]
                    if y not in d and legal(y): d[y]=d[x]+1;q.append(y)
    con={i:set() for i in range(1,n+1)};cw={t:set() for t in range(1,w+1)}
    def c(x,y): D_=dict(b=con,w=cw);D_[x[0]][x[1]].add(y);D_[y[0]][y[1]].add(x)
    for t in range(1,w+1):
        c(('w',t),('b',t)); 
        if t>1:c(('w',t),('w',t-1))
    for i in range(2,n+1):
        c(('b',i),('b',i-1))
        if i>2:c(('b',i),('w',i-2))
    print('n',n,'bars',n+w,'distance',d[g],'formula',3*2**n-2*n-2,'most contacts',max(map(len,[*con.values(),*cw.values()])),flush=True)
# list of cases in theorem 4(b)
V,adj=grid((3,3));cases=set()
for m in range(1,1<<9):
    R={V[i] for i in range(9) if m>>i&1}
    if pieces(adj,R)>1: continue
    for X in product((0,1),repeat=3):
        for Y in product((0,1),repeat=3):
            Z={c for c in R if X[c[0]] and Y[c[1]]}
            # a closed cell in a row and a column that both miss a cell
            if not any(any((a,b) not in R for b in range(3)) and any((a_,b) not in R for a_ in range(3)) and True for (a,b) in Z): continue
            near=Z|{y for z in Z for y in adj[z]}
            cases.add((pieces(adj,Z),len(R-near)))
mxs=[c for c in cases if not any(d!=c and d[0]>=c[0] and d[1]>=c[1] for d in cases)]
print('cases (parts, far cells) largest',sorted(mxs),'x^3',2.31**3,[c*2.31+2*r for c,r in mxs])
