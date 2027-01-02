# components of shortest words under adjacent swaps, and the count ratio, on random complexes with 6 and 7 labels
import itertools,random,time,math
def paths(K,A,B):
    d={A:0};q=[A]
    while q and B not in d:
        r=[]
        for s in q:
            for i in range(N):
                t=s^(1<<i)
                if t in K and t not in d:d[t]=d[s]+1;r.append(t)
        q=r
    if B not in d:return None
    out=[];st=[(B,(B,))]
    while st:
        s,p=st.pop()
        if s==A:out.append(p[::-1]);continue
        for i in range(N):
            t=s^(1<<i)
            if t in d and d[t]==d[s]-1:st.append((t,(t,)+p) if 0 else (t,p+(t,)))
        if len(out)>3000:return 'big'
    return out
def comps(P):
    ix={p:i for i,p in enumerate(P)};par=list(range(len(P)))
    def f(x):
        while par[x]!=x:par[x]=par[par[x]];x=par[x]
        return x
    for p in P:
        for i in range(1,len(p)-1):
            m=p[i-1]^p[i]^p[i+1]
            q=p[:i]+(m,)+p[i+1:]
            if q in ix:par[f(ix[q])]=f(ix[p])
    return len({f(i) for i in range(len(P))})
def cc(V,E):
    p={v:v for v in V}
    def f(x):
        while p[x]!=x:x=p[x]
        return x
    for a,b in E:p[f(a)]=f(b)
    return len({f(v) for v in V})
def bits(s):return [i for i in range(N) if s>>i&1]
def predict(K,A,B):
    if A&B:return 1
    adj=lambda a,b:(1<<a|1<<b) in K
    Xa,Xb=bits(A),bits(B)
    V=[(a,b) for a in Xa for b in Xb if adj(a,b)]
    if V:
        E=[(u,v) for u,v in itertools.combinations(V,2) if (u[0]==v[0] or u[1]==v[1]) and (1<<u[0]|1<<u[1]|1<<v[0]|1<<v[1]) in K]
        return cc(V,E)
    # interior lists
    lev=[[x] for x in range(N) if not A>>x&1 and any(adj(a,x) for a in Xa)]
    seen=set(Xa)|{l[0] for l in lev}
    def side(S,x):
        V=[a for a in S if adj(a,x)];return cc(V,[(a,b) for a,b in itertools.combinations(V,2) if (1<<a|1<<b|1<<x) in K])
    while lev:
        hit=[l for l in lev if any(adj(l[-1],b) for b in Xb)]
        if hit:return sum(side(Xa,l[0])*side(Xb,l[-1]) for l in hit)
        nx=[l+[y] for l in lev for y in range(N) if y not in seen and adj(l[-1],y)]
        seen|={l[-1] for l in nx};lev=nx
    return 0
random.seed(3);t=time.time();n=0;bad=0
while time.time()-t<100:
    N=random.choice((6,7)); K={1<<i for i in range(N)}
    pr=[0,0,random.random(),random.random(),random.random(),random.random(),.5,.5]
    for k in range(2,N+1):
        for c in itertools.combinations(range(N),k):
            s=sum(1<<i for i in c)
            if all(s^(1<<i) in K for i in c) and random.random()<pr[min(k,7)]:K.add(s)
    L=sorted(K)
    for _ in range(25):
        A,B=random.choice(L),random.choice(L);P=paths(K,A,B)
        if P=='big':continue
        c=0 if P is None else comps(P);n+=1
        if c!=predict(K,A,B):bad+=1;print('MISMATCH',N,A,B,c,predict(K,A,B),L);break
    if bad:break
print('endpoint pairs',n,'mismatches',bad)
