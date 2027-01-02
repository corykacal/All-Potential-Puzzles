import itertools
from collections import deque
def legal(k):
    def ok(x,y): return y==-1 or x==k or x-y in(0,1) or x-y>=3
    return ok
def run(h,k):
    ok=legal(k); L=lambda p: all(ok(p[i],p[j]) for i in range(h) for j in range(i+1,h)) and all((-1 if i else 0)<=p[i]<=k for i in range(h))
    s=(0,)*h;t=(k,)*h
    def rounds(p):
        opts=[[d for d in (-1,0,1) if not d or L(p[:i]+(p[i]+d,)+p[i+1:])] for i in range(h)]
        for d in itertools.product(*opts):
            if any(d) and all(L(tuple(p[i]+(d[i] if m>>i&1 else 0) for i in range(h))) for m in range(1<<h)): yield sum(map(abs,d)),tuple(map(sum,zip(p,d)))
    D={s:0};Q=deque([s]);order=[];mv={}
    while Q:
        p=Q.popleft();order.append(p);mv[p]=list(rounds(p))
        for c,q in mv[p]:
            if q not in D: D[q]=D[p]+1;Q.append(q)
    S={s:0};Q=deque([s]);o=[]
    while Q:
        p=Q.popleft();o.append(p)
        for c,q in mv[p]:
            if c==1 and q not in S: S[q]=S[p]+1;Q.append(q)
    R={s:0}
    for p in o:
        for c,q in mv[p]:
            if S[q]==S[p]+c: R[q]=min(R.get(q,9**9),R[p]+1)
    return S[t],R[t],D[t],len(S)
for h,ks in((2,(3,4,5,6,8,10,20,40)),(3,(6,9,12,16))):
    for k in ks: print(h,k,run(h,k),'claim',h*k,h*k,k+5*h-4,flush=True)
