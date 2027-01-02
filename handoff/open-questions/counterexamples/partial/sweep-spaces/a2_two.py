# intersections of two shifted complexes in arbitrary orders: Betti by counting, torsion mod 2 v 3, other components graphs
import random, itertools, time, sys
def shifted(n,order,gens):
    # order: list earliest..latest ; generate all faces <= gens componentwise
    pos={v:i for i,v in enumerate(order)}
    G=[sorted(pos[v] for v in g) for g in gens]
    F=set()
    for g in G:
        for k in range(len(g)+1):
            # subsets then decreasing: a k-set a1<..<ak allowed iff exists top k-subset domination: a_i<=g_{len-k+i}
            top=g[len(g)-k:]
            for a in itertools.combinations(range(n),k):
                if all(x<=y for x,y in zip(a,top)): F.add(frozenset(order[i] for i in a))
    return F
def rank(rows,p):
    rows=[dict(r) for r in rows if r]; piv={}; rk=0
    for r in rows:
        r=dict(r)
        while r:
            c=min(r)
            if c in piv:
                q=piv[c]; f=r[c]
                for k,v in q.items():
                    w=(r.get(k,0)-f*v)%p
                    if w: r[k]=w
                    else: r.pop(k,None)
            else:
                inv=pow(r[c],-1,p); piv[c]={k:v*inv%p for k,v in r.items()}; rk+=1; break
    return rk
def betti(F,p):
    by={}
    for s in F: by.setdefault(len(s),[]).append(tuple(sorted(s)))
    m=max(by); ranks={}
    for k in range(1,m+1):
        idx={s:i for i,s in enumerate(by[k-1])}
        ranks[k]=rank([{idx[s[:i]+s[i+1:]]:(1 if i%2==0 else p-1) for i in range(k)} for s in by[k]],p)
    return [len(by[k])-ranks.get(k,0)-ranks.get(k+1,0) for k in range(m+1)]  # reduced, index k = dim k-1
def formula(F,A,o1,o2,n):
    p1={v:i for i,v in enumerate(o1)}; p2={v:i for i,v in enumerate(o2)}
    M=[v for v in o1 if not any(p1[u]<p1[v] and p2[u]<p2[v] for u in range(n))]
    nxt={M[i]:(M[i+1] if i+1<len(M) else None) for i in range(len(M))}
    Fs=[0]*(n+3); P=[0]*(n+3)
    for s in F:
        Fs[len(s)]+=1
        t=set(); ok=True
        for v in s:
            if v in nxt:
                if nxt[v] is None: ok=False;break
                t.add(nxt[v])
            else: t.add(v)
        if ok and frozenset(t) in F and len(t)==len(s): P[len(s)]+=1
    return [P[k]+P[k+1]-Fs[k+1] for k in range(n+1)]
random.seed(5); t=time.time(); N=0; stats=[0]*4; dims=set()
while time.time()-t<float(sys.argv[1]):
    n=random.randint(1,8); o1=list(range(n)); o2=o1[:]; random.shuffle(o1)
    if random.random()<.5: o2=o1[::-1]
    else: random.shuffle(o2)
    if random.random()<.5:
        def gens(): return [random.sample(range(n),random.randint(0,n)) for _ in range(random.randint(1,4))]
        K=shifted(n,o1,gens())&shifted(n,o2,gens())
    else:
        x=[random.randint(0,6) for _ in range(n)]; y=[random.randint(0,6) for _ in range(n)]
        if random.random()<.6: 
            s=random.randint(6,12); y=[max(0,s-a+random.randint(0,1)) for a in x]
        a=random.randint(0,max(1,sum(x))); b=random.randint(0,max(1,sum(y)))
        o1=sorted(range(n),key=lambda i:(x[i],y[i],i)); o2=sorted(range(n),key=lambda i:(y[i],x[i],i))
        K={frozenset(c) for k in range(n+1) for c in itertools.combinations(range(n),k) if sum(x[i] for i in c)<=a and sum(y[i] for i in c)<=b}
    if not K: continue
    N+=1
    b2=betti(K,2); b3=betti(K,3); f=formula(K,None,o1,o2,n)
    f=f[:len(b2)]
    if b2!=b3: print('TORSION?',n,o1,o2,sorted(map(sorted,K)))
    if f!=b2: print('FORMULA',n,o1,o2,b2,f,sorted(map(sorted,K))); break
    # triangles in one component
    V=[next(iter(s)) for s in K if len(s)==1]; par={v:v for v in V}
    def find(v):
        while par[v]!=v: v=par[v]
        return v
    for s in K:
        if len(s)==2: a,b=s; par[find(a)]=find(b)
    tri={find(next(iter(s))) for s in K if len(s)==3}
    if len(tri)>1: print('two triangle components',o1,o2,sorted(map(sorted,K)))
    c=len({find(v) for v in V}); stats[min(c,3)]+=1; dims.add(tuple(b2))
print('instances',N,'by components 0,1,2,3+',stats,'distinct Betti vectors',len(dims))
