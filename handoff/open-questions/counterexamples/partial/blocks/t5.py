"""Compare the ladder conditions with the search for all puzzles up to renaming."""
import sys,time
import networkx as nx
from itertools import permutations
from findm import *
def classes(N):
    pr=[(u,v) for u in range(N) for v in range(N) if u!=v]; seen=set()
    for m in range(1<<len(pr)):
        E={pr[i] for i in range(len(pr)) if m>>i&1}
        can=min(tuple(sorted((g[u],g[v]) for u,v in E)) for g in permutations(range(N)))
        if can not in seen: seen.add(can); yield can
def conds(N,E):
    E=set(E); two={e for e in E if e[::-1] in E}
    one=E-two
    rung=E|{(p,p) for p in range(N)}
    G=nx.Graph(); G.add_nodes_from(rung); eq=lambda a,b:a==b or (a,b) in two
    G.add_edges_from((a,b) for a,b in combinations(sorted(rung),2) if eq(a[0],b[0]) and eq(a[1],b[1]))
    O=G.subgraph(rung)   # every one-way move lies in one ladder class with the others of its component
    S=nx.Graph(); S.add_nodes_from(range(N)); S.add_edges_from(E)
    T2=True; slide=True
    for c in nx.connected_components(S):
        o=[e for e in one if e[0] in c]
        if not o: continue
        cl=[k for k in nx.connected_components(G) if k&set(o)]
        if len(cl)>1: T2=False
        for k in cl:
            if not k-one: slide=False
    D=nx.Graph(); D.add_nodes_from(range(N)); D.add_edges_from(two)
    return dict(pair=T2, rod=nx.is_connected(S) and slide, conn=nx.is_connected(S), none=not one)
N=int(sys.argv[1]); cap=int(sys.argv[2]); lim=float(sys.argv[3]); T=time.time()
cnt={}; odd=[]
for E in classes(N):
    Z={p:{v for u,v in E if u==p} for p in range(N)}
    c=conds(N,E)
    for kind,ok in(('free',c['rod']),('R3',c['rod']),('BR2',c['pair'])):
        r=least(Z,kind,True,cap,lim); f=r is not None and r[0]!='time'
        key=(kind,'condition holds' if ok else 'condition fails','found' if f else 'not found'); cnt[key]=cnt.get(key,0)+1
        if f and not ok: print('CONTRADICTION',kind,E,r)
        if ok and not f: odd.append((kind,E,r))
print(N,'time',round(time.time()-T,1))
for k in sorted(cnt): print(k,cnt[k])
for o in odd: print('open',o)
