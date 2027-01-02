"""Independent tools: legal poses of guided bars with pair contacts, pieces, loops."""
import itertools
def poses(sizes, ok):
    """ok(a,x,b,y) for a<b, place x of bar a and y of bar b; list all legal poses"""
    N=len(sizes)
    good={(a,b):[sum(1<<y for y in range(sizes[b]) if ok(a,x,b,y)) for x in range(sizes[a])] for a in range(N) for b in range(a+1,N)}
    out=[]
    def rec(i,p,m):
        if i==N: out.append(tuple(p)); return
        mm=m[i]
        for x in range(sizes[i]):
            if mm>>x&1:
                m2=m[:]
                bad=False
                for b in range(i+1,N):
                    m2[b]&=good[i,b][x]
                    if not m2[b]: bad=True;break
                if not bad: rec(i+1,p+[x],m2)
    rec(0,[],[(1<<s)-1 for s in sizes]); return out
def up(p,i): return p[:i]+(p[i]+1,)+p[i+1:]
def cubes(P):
    """cells by dimension: (lowest corner, set of directions)"""
    S=set(P); N=len(P[0]) if P else 0
    levels=[[(p,()) for p in P]]
    while levels[-1]:
        cur=set(levels[-1]); nx=[]
        for (p,D) in levels[-1]:
            for i in range((D[-1]+1) if D else 0,N):
                if (up(p,i),D) in cur: nx.append((p,D+(i,)))
        levels.append(nx)
    return levels[:-1]
def betti(P):
    """ranks over the field with two elements"""
    L=cubes(P)
    if not L: return []
    rk=[0]
    for d in range(1,len(L)):
        ix={c:i for i,c in enumerate(L[d-1])}; piv={}; r=0
        for (p,D) in L[d]:
            v=0
            for j in range(d):
                E=D[:j]+D[j+1:]
                v^=1<<ix[(p,E)]; v^=1<<ix[(up(p,D[j]),E)]
            while v:
                h=v.bit_length()
                if h in piv: v^=piv[h]
                else: piv[h]=v;r+=1;break
        rk.append(r)
    rk.append(0)
    b=[len(L[d])-rk[d]-rk[d+1] for d in range(len(L))]
    while len(b)>1 and b[-1]==0:b.pop()
    return b
def pieces(P):
    S=set(P);seen=set();out=[]
    for s in P:
        if s in seen: continue
        seen.add(s);st=[s];c=[]
        while st:
            p=st.pop();c.append(p)
            for i in range(len(p)):
                for q in (up(p,i),p[:i]+(p[i]-1,)+p[i+1:]):
                    if q in S and q not in seen: seen.add(q);st.append(q)
        out.append(c)
    return out
def nb(p,S):
    for i in range(len(p)):
        for q in (up(p,i),p[:i]+(p[i]-1,)+p[i+1:]):
            if q in S: yield q
def quotient(P,read):
    """read(p)=state or None. Stations = poses with one name. Returns problems, list of corridors as sorted tuples of touched states"""
    S=set(P);st={};none=[]
    for p in P:
        r=read(p)
        (none.append(p) if r is None else st.setdefault(r,[]).append(p))
    prob=[]
    for r,c in st.items():
        if len(pieces(c))!=1: prob.append(('station in pieces',r))
        for p in c:
            for q in nb(p,S):
                rr=read(q)
                if rr is not None and rr!=r: prob.append(('stations touch',r,rr))
    cor=[]
    for c in pieces(none):
        t=set(read(q) for p in c for q in nb(p,S))-{None}
        cor.append((tuple(sorted(t)),c))
    return prob,st,cor
def graphs(n):
    E=list(itertools.combinations(range(n),2))
    for m in range(1<<len(E)): yield [e for i,e in enumerate(E) if m>>i&1]
def graph_b(n,E):
    par=list(range(n))
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    c=n
    for a,b in E:
        a,b=f(a),f(b)
        if a!=b: par[a]=b;c-=1
    return c,len(E)-n+c
