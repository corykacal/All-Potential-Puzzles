import itertools,sys,time
def parts(l):
    if not l: yield []; return
    a,*r=l
    for p in parts(r):
        yield [[a]]+p
        for i in range(len(p)): yield p[:i]+[[a]+p[i]]+p[i+1:]
def pinj(N):
    def rec(i,used):
        if i==N: yield (); return
        for t in [None]+[t for t in range(N) if t not in used]:
            for r in rec(i+1,used|({t} if t is not None else set())): yield (t,)+r
    return rec(0,frozenset())
def inv(f):
    g=[None]*len(f)
    for i,t in enumerate(f):
        if t is not None: g[t]=i
    return tuple(g)
def run(N,G,K,limit=1e18):
    n=N-G; t0=time.time(); best=0
    P=[f for f in pinj(N) if any(t is not None for t in f)]
    seen=set()
    for pn in parts(list(range(n))):
        sig=tuple(sorted(map(len,pn)))
        if sig in seen: continue
        seen.add(sig)
        for pg in parts(list(range(n,N))):
            C=pn+pg; cl={s:i for i,c in enumerate(C) for s in c}; k=len(pn)
            def act(f):
                out=[]
                for c in C:
                    im={cl[f[s]] for s in c if f[s] is not None}
                    if len(im)>1: return None
                    out.append((im.pop() if im else None, all(f[s] is not None for s in c)))
                return tuple(out)
            A=set()
            for f in P:
                a=act(f); b=act(inv(f))
                if a and b: A.add((a,b))
            A=list({frozenset(x) for x in A})
            def hit(acts):
                ok={i for i in range(k,len(C))}
                ch=True
                while ch:
                    ch=False
                    for i in range(k):
                        if i not in ok and any(a[i][1] and a[i][0] in ok for a in acts): ok.add(i); ch=True
                if len(ok)<len(C): return False
                full=frozenset(range(k)); S={full}; st=[full]
                while st:
                    B=st.pop()
                    if not B: return False
                    for a in acts:
                        T=set()
                        for i in B:
                            j,s=a[i]
                            if not s: T.add(i)
                            if j is not None and j<k: T.add(j)
                        T=frozenset(T)
                        if T not in S: S.add(T); st.append(T)
                return True
            for kk in range(1,K+1):
                for c in itertools.combinations(A,kk):
                    acts=[a for x in c for a in x]
                    if hit(acts): print("FAIL",N,G,C,kk,c); return True
                    if time.time()-t0>limit: print("timeout",N,G); return None
    print("none",N,G,K,round(time.time()-t0,1)); return False
for N in range(2,7):
    for G in range(1,N):
        run(N,G,3 if N<=5 else 2,150)
