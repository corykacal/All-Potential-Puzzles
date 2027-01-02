"""All flows of excess S with zero rows/cancellation, up to iso x colour rotation x sign. Prints for C++."""
import sys
from itertools import product, combinations
from collections import Counter, defaultdict
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher, numerical_edge_match
S=int(sys.argv[1]); maxv=int(sys.argv[2])
def walks(L):
    def go(w,mx):
        if len(w)==L:
            if w[-1]!=w[0]: yield tuple(w)
            return
        for x in range(mx+1):
            if x!=w[-1]: yield from go(w+[x],max(mx,x+1))
    yield from go([0],1)
def parts(n,m):
    if n==0: yield (); return
    for a in range(min(n,m),1,-1):
        for r in parts(n-a,a): yield (a,)+r
buckets=defaultdict(list)
def graph(c):
    G=nx.Graph()
    for (a,b),x in c.items(): G.add_edge(a,b,w=x)
    return G
em=numerical_edge_match('w',0)
def addg(c):
    G=graph(c); k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='w',iterations=3)
    for H in buckets[k]:
        if nx.is_isomorphic(G,H,edge_match=em): return
    buckets[k].append(G)
comp={}
def comps(L):
    if L not in comp:
        seen=set()
        for w in walks(L):
            c=Counter(tuple(sorted((w[i],w[(i+1)%L]))) for i in range(L)); seen.add(tuple(sorted(c.items())))
        # dedupe iso
        loc=defaultdict(list); out=[]
        for s in seen:
            G=graph(dict(s)); k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='w',iterations=3)
            if any(nx.is_isomorphic(G,H,edge_match=em) for H in loc[k]): continue
            loc[k].append(G); out.append(dict(s))
        comp[L]=out
    return comp[L]
for p in parts(S,S):
    for choice in product(*(comps(L) for L in p)):
        c={}; off=0
        for d in choice:
            for (a,b),x in d.items(): c[a+off,b+off]=x
            off+=max(b for a,b in d)+1
        if off<=maxv: addg(c)
graphs=[G for b in buckets.values() for G in b]
print('graphs',len(graphs),file=sys.stderr)
def cand(d):
    r=range(-d,d+1); out=[]
    for t in product(r,repeat=3):
        n=sum(map(abs,t))
        if n<=d and (n-d)%2==0 and (t[0]+2*t[1]+4*t[2])%7==0:
            z=(d-n)//2
            for a in range(z+1):
                for b in range(z-a+1): out.append((t,(a,b,z-a-b)))
    return out
C={d:cand(d) for d in range(3,S+3)}
def rank(M):
    import fractions
    M=[list(map(fractions.Fraction,r)) for r in M]; r=0
    for c in range(3):
        k=next((i for i in range(r,len(M)) if M[i][c]),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]
        for i in range(r+1,len(M)):
            q=M[i][c]/M[r][c]
            M[i]=[x-q*y for x,y in zip(M[i],M[r])]
        r+=1
    return r
tot=0
for G in graphs:
    G=nx.convert_node_labels_to_integers(G); cyc=G.number_of_edges()-G.number_of_nodes()+nx.number_connected_components(G)
    if cyc<2: continue
    E=sorted(tuple(sorted(e)) for e in G.edges); cost=[G[a][b]['w'] for a,b in E]; last={v:max(i for i,e in enumerate(E) if v in e) for v in G}
    auts=[m for m in GraphMatcher(G,G,edge_match=em).isomorphisms_iter()]
    idx={e:i for i,e in enumerate(E)}; res=[]; 
    bal={v:(0,0,0) for v in G}; cur=[]
    def go(i):
        if i==len(E):
            used=[any(r[c] or z[c] for r,z in cur) for c in range(3)]; nz=[any(r[c] for r,z in cur) for c in range(3)]
            if used==nz and sum(nz)>=2 and rank([r for r,z in cur])==sum(nz): res.append(tuple(cur))
            return
        u,w=E[i]
        for r,z in C[cost[i]+2]:
            bu,bw=bal[u],bal[w]; nu=tuple(x-y for x,y in zip(bu,r)); nw=tuple(x+y for x,y in zip(bw,r))
            if (last[u]==i and any(nu)) or (last[w]==i and any(nw)): continue
            bal[u],bal[w]=nu,nw; cur.append((r,z)); go(i+1); cur.pop(); bal[u],bal[w]=bu,bw
    go(0)
    seen=set()
    for f in res:
        if f in seen: continue
        orb=set()
        for m in auts:
            g=[None]*len(E)
            for (a,b),(r,z) in zip(E,f):
                x,y=m[a],m[b]
                if x<y: g[idx[x,y]]=(r,z)
                else: g[idx[y,x]]=(tuple(-t for t in r),z)
            for s in (1,-1):
                for k in range(3):
                    orb.add(tuple((tuple(s*r[(i+k)%3] for i in range(3)),tuple(z[(i+k)%3] for i in range(3))) for r,z in g))
        seen|=orb; tot+=1
        print(G.number_of_nodes(),len(E))
        for (a,b),(r,z) in zip(E,f): print(a,b,*r,*z)
print('flows',tot,file=sys.stderr)
