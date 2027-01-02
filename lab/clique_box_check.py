# machine: pieces x_0..x_{N-1}, chain y_1..y_{N-3}; clauses: not u or not v or s_uv ; split long clause. reading = least u with x_u on
import itertools,sys
def clauses(N,edges):
    C=[]
    for u in range(N):
        for v in range(u+1,N):
            if (u,v) not in edges: C.append([(u,0),(v,0)])
    L=N
    if N<=3: C.append([(i,1) for i in range(N)]); K=N
    else:
        K=N+N-3
        C.append([(0,1),(1,1),(N,1)])
        for i in range(2,N-2): C.append([(N+i-2,0),(i,1),(N+i-1,1)])
        C.append([(K-1,0),(N-2,1),(N-1,1)])
    return C,K
for N in range(1,6):
    P=list(itertools.combinations(range(N),2)); bad=0;cnt=0
    for m in range(1<<len(P)):
        E={p for i,p in enumerate(P) if m>>i&1}
        C,K=clauses(N,E)
        S=[s for s in itertools.product((0,1),repeat=K) if all(any(s[i]==b for i,b in c) for c in C)]
        SS=set(S); rd={s:min(i for i in range(N) if s[i]) for s in S}
        par={s:s for s in S}
        def f(a):
            while par[a]!=a: par[a]=par[par[a]]; a=par[a]
            return a
        Q=set()
        for s in S:
            for i in range(K):
                t=s[:i]+(1-s[i],)+s[i+1:]
                if t in SS:
                    if rd[s]==rd[t]: par[f(s)]=f(t)
                    else: Q.add(tuple(sorted((rd[s],rd[t]))))
        comps={}
        for s in S: comps.setdefault(rd[s],set()).add(f(s))
        # exact: fibres nonempty+connected, and from EVERY state (fibre connected) each edge available, no others
        ok=len(comps)==N and all(len(c)==1 for c in comps.values()) and Q==E
        cnt+=1; bad+=not ok
    print(N,"graphs",cnt,"bad",bad,"pieces",K,"rules with switches",len(P)+(max(N-2,1)))
