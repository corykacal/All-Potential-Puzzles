# laminar basis  <=> outerplanar, all graphs n<=7 with >=1 edge; plus direct order dimension via SAT for small ones
import itertools, networkx as nx, time
from networkx.generators.atlas import graph_atlas_g
from pysat.solvers import Cadical153
def outerplanar(G):
    H=G.copy(); H.add_edges_from(('apex',v) for v in G.nodes()); return nx.check_planarity(H)[0]
def laminar(G):
    # exists spanning forest such that fundamental path supports are laminar
    E=list(G.edges()); comps=nx.number_connected_components(G); r=G.number_of_nodes()-comps
    for T in itertools.combinations(E,r):
        F=nx.Graph(); F.add_nodes_from(G); F.add_edges_from(T)
        if not nx.is_forest(F): continue
        sup=[]
        ok=True
        for e in E:
            if F.has_edge(*e): continue
            p=nx.shortest_path(F,*e); s=frozenset(frozenset(x) for x in zip(p,p[1:]))
            for t in sup:
                if s&t and not s<=t and not t<=s: ok=False;break
            if not ok: break
            sup.append(s)
        if ok: return True
    return False
def orderdim_le(G,R):
    E=list(G.edges()); m=len(E); V=list(G); 
    vid=itertools.count(1); S=Cadical153()
    b={}
    for r in range(R):
        for i in range(m):
            for j in range(i+1,m):
                x=next(vid); b[r,i,j]=x; b[r,j,i]=-x
        for i,j,k in itertools.permutations(range(m),3): S.add_clause([-b[r,i,j],-b[r,j,k],b[r,i,k]])
    seen=set()
    for c in itertools.product((0,1),repeat=len(V)):
        col=dict(zip(V,c)); pos=frozenset(i for i,(u,v) in enumerate(E) if col[u]!=col[v])
        if not pos or pos in seen: continue
        seen.add(pos); Z=[i for i in range(m) if i not in pos]
        if not Z: continue
        for v in pos:
            w=[]
            for r in range(R):
                y=next(vid); w.append(y)
                for z in Z: S.add_clause([-y,b[r,v,z]])
            S.add_clause(w)
    return S.solve()
t=time.time(); bad=0;cnt=0;o=0
for G in graph_atlas_g():
    if G.number_of_edges()==0: continue
    a=outerplanar(G); l=laminar(G); cnt+=1; o+=a
    if a!=l: bad+=1; print('MISMATCH',G.edges())
print('graphs',cnt,'outerplanar',o,'mismatch',bad,time.time()-t)
cnt=0
for G in graph_atlas_g():
    n=G.number_of_nodes()
    if n>5 or G.number_of_edges()==0: continue
    r=n-nx.number_connected_components(G); cnt+=1
    if orderdim_le(G,r)!=outerplanar(G): print('ORDER MISMATCH',G.edges())
    if r>1 and orderdim_le(G,r-1): print('below rank',G.edges())
print('order test graphs',cnt,time.time()-t)
# theta graphs
def theta(ls,z):
    G=nx.Graph()
    for i,l in enumerate(ls):
        p=['s']+[(i,j) for j in range(l-1)]+['t']; nx.add_path(G,p)
    if z: G.add_edge('s','t')
    return G
for ls in [(2,),(3,),(2,2),(2,3),(2,2,2),(2,2,3),(2,3,3),(2,2,2,2),(2,2,2,3)]:
    for z in (0,1):
        f=sum(l-1 for l in ls)+(len(ls)+1)//2; G=theta(ls,z)
        t0=time.time(); up=orderdim_le(G,f); lo=orderdim_le(G,f-1) if f>1 else False
        print(ls,z,'formula',f,'feasible',up,'feasible one fewer',lo,round(time.time()-t0,1),flush=True)
