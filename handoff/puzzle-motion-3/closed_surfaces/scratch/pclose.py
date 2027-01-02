# quotient of the ring-of-five complex by a code A, parts = sets of letters (parallel copies allowed); compute the pair closure.
import itertools, sys
from itertools import combinations, product

def setup(A, n, parts, edges):
    """A: list of generators (bitmasks). parts: list of sets of letters. edges: joined letters."""
    span={0}
    for a in A: span|={x^a for x in span}
    rep=lambda x: min(x^a for a in span)
    V=sorted({rep(x) for x in range(1<<n)})
    joined={frozenset(e) for e in edges}
    # walls: classes of edges (v,i)~(v^e_j,i), j joined to i. orient?
    par={}
    def find(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for v in V:
        for i in range(n): par[(v,i)]=(v,i)
    def uni(a,b): par[find(a)]=find(b)
    for v in V:
        for i in range(n):
            uni((v,i),(rep(v^(1<<i)),i))
            for j in range(n):
                if frozenset((i,j)) in joined: uni((v,i),(rep(v^(1<<j)),i))
    wall={k:find(k) for k in par}
    return V,rep,wall,joined

def closure(A,n,parts,edges,verbose=True):
    V,rep,wall,joined=setup(A,n,parts,edges)
    # letters used in several parts: order of parallel copies. An edge (v,i) is crossed as a path: parts containing i in order, direction matters for two-sidedness.
    # orientation of walls: side function per wall: v side +/-
    side={}
    ok=True
    for w in set(wall.values()):
        v0,i=w
        side[(v0,i)]=0
        st=[v0]; seen={v0:0}
        while st:
            v=st.pop()
            u=rep(v^(1<<i))
            for x,s in [(u,1-seen[v])]+[(rep(v^(1<<j)),seen[v]) for j in range(n) if frozenset((i,j)) in joined]:
                if x in seen:
                    if seen[x]!=s: ok=False
                else: seen[x]=s; st.append(x)
        for v,s in seen.items(): side[(v,i)]=s
    if not ok: print('one sided wall'); return None
    k=len(parts)
    use={i:[p for p in range(k) if i in parts[p]] for i in range(n)}
    # regions of part p
    reg=[]
    for p in range(k):
        r={}
        for v in V:
            if v in r: continue
            r[v]=v; st=[v]
            while st:
                x=st.pop()
                for i in range(n):
                    if i in parts[p]: continue
                    y=rep(x^(1<<i))
                    if y not in r: r[y]=v; st.append(y)
        reg.append(r)
    # cells of S: vertices v; edges (v,i) subdivided in order of use[i] from side 0 to side 1; squares product
    # position of part p along edge coordinate: along edge i at stage t (0..2m): part use[i][q] is at region(start) if t<2q+1, wall if t==2q+1, region(end) if t>2q+1
    cells=set()
    def edgepos(v,i,t):
        # v on side 0
        u=rep(v^(1<<i)); d={}
        for q,p in enumerate(use[i]):
            d[p]=('r',reg[p][v]) if t<2*q+1 else (('w',wall[(v,i)]) if t==2*q+1 else ('r',reg[p][u]))
        return d
    for v in V:
        cells.add(tuple(('r',reg[p][v]) for p in range(k)))
        for i in range(n):
            if side[(v,i)]: continue
            for t in range(2*len(use[i])+1):
                d=edgepos(v,i,t)
                cells.add(tuple(d.get(p,('r',reg[p][v])) for p in range(k)))
            for j in range(n):
                if frozenset((i,j)) not in joined: continue
                for t in range(2*len(use[i])+1):
                    for s in range(2*len(use[j])+1):
                        # square at v, directions i,j ; need v on side 0 of both
                        if side[(v,j)]: continue
                        d1=edgepos(v,i,t); d2=edgepos(v,j,s)
                        # parts containing both i and j do not exist
                        dd=dict(d1); dd.update(d2)
                        cells.add(tuple(dd.get(p,('r',reg[p][v])) for p in range(k)))
    nS=len(cells)
    # expected number of cells of subdivided S
    exp=len(V)
    Eset={(min(v,rep(v^(1<<i))),i) for v in V for i in range(n)}
    exp+=sum((2*len(use[i])-1)+0 for (v,i) in Eset)
    Sq={(min(v,rep(v^(1<<i)),rep(v^(1<<j)),rep(v^(1<<i)^(1<<j))),i,j) for v in V for i,j in combinations(range(n),2) if frozenset((i,j)) in joined}
    exp+=sum((2*len(use[i])-1)*(2*len(use[j])-1) for v,i,j in Sq)
    rel={(a,b):{(c[a],c[b]) for c in cells} for a,b in combinations(range(k),2)}
    pos=[sorted({c[p] for c in cells}) for p in range(k)]
    P=[()]
    for p in range(k):
        P=[x+(y,) for x in P for y in pos[p] if all((x[q],y) in rel[q,p] for q in range(p))]
    P=set(P)
    if verbose: print('parts',parts,'V',len(V),'squares',len(Sq),'cells of S',nS,'expected',exp,'closure',len(P),[len(x) for x in pos])
    return cells,P,exp
if __name__=='__main__':
    C5=[(i,(i+1)%5) for i in range(5)]
    b=lambda s:sum(1<<i for i,c in enumerate(s) if c=='1')
    A=[b('11111'),b('10100')]
    closure(A,5,[{0,2},{1,3},{1,4}],C5)
    closure(A,5,[{0,2},{1,3},{4}],C5)
    closure(A,5,[{0,2},{1,3},{1,4},{0,3},{2,4}],C5)
