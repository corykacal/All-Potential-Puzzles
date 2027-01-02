# legal states: nonempty vertex sets of size<=2 that are vertices or edges of G, as 3-clauses with a chain for the long clause
import itertools as it
def rank2(rows):
    piv={}
    r=0
    for x in rows:
        while x:
            h=x.bit_length()-1
            if h in piv: x^=piv[h]
            else: piv[h]=x; r+=1; break
    return r
def run(N):
    bad=0;cnt=0
    prs=list(it.combinations(range(N),2)); ny=max(N-3,0); n=N+ny
    for bits in range(1<<len(prs)):
        E={p for i,p in enumerate(prs) if bits>>i&1}
        cl=[[(u,0),(v,0)] for u,v in prs if (u,v) not in E]
        cl+=[[(a,0),(b,0),(c,0)] for a,b,c in it.combinations(range(N),3)]
        if N<=3: cl.append([(i,1) for i in range(N)])
        else:
            cl.append([(0,1),(1,1),(N,1)])
            for j in range(ny-1): cl.append([(N+j,0),(2+j,1),(N+j+1,1)])
            cl.append([(N+ny-1,0),(N-2,1),(N-1,1)])
        ok=[s for s in range(1<<n) if all(any((s>>v&1)==b for v,b in c) for c in cl)]
        S=set(ok); idx={s:i for i,s in enumerate(ok)}
        rd=lambda s:min(i for i in range(N) if s>>i&1)
        edges=[(s,s|1<<i) for s in ok for i in range(n) if not s>>i&1 and s|1<<i in S]
        # quotient graph and fibres
        Q=set(); par=list(range(len(ok)))
        def f(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for a,b in edges:
            if rd(a)!=rd(b): Q.add(tuple(sorted((rd(a),rd(b)))))
            else: par[f(idx[a])]=f(idx[b])
        comps={}
        for s in ok: comps.setdefault(rd(s),set()).add(f(idx[s]))
        good=Q==E and len(comps)==N and all(len(c)==1 for c in comps.values())
        # homology over GF(2) up to dim 2
        faces=[dict() for _ in range(4)]
        for s in ok:
            free=[i for i in range(n) if not s>>i&1]
            for k in range(4):
                for c in it.combinations(free,k):
                    if all(s|sum(1<<c[i] for i in range(k) if m>>i&1) in S for m in range(1<<k)):
                        faces[k][(s,c)]=len(faces[k])
        rk=[0]
        for k in range(1,4):
            rows=[]
            for (s,c) in faces[k]:
                x=0
                for i in c:
                    d=tuple(j for j in c if j!=i)
                    x^=1<<faces[k-1][(s,d)]; x^=1<<faces[k-1][(s|1<<i,d)]
                rows.append(x)
            rk.append(rank2(rows))
        b=[len(faces[k])-rk[k]-rk[k+1] for k in range(3)]
        # betti of G
        p=list(range(N))
        def g(x):
            while p[x]!=x: x=p[x]
            return x
        for u,v in E: p[g(u)]=g(v)
        c0=len({g(i) for i in range(N)}); b1=len(E)-N+c0
        good=good and b==[c0,b1,0]
        bad+=not good; cnt+=1
    print(N,cnt,"graphs, failures",bad)
for N in range(1,6): run(N)
