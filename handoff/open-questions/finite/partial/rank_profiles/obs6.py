from itertools import combinations, permutations
import networkx as nx
S=range(6)
trip=[frozenset(c) for c in combinations(S,3)]; pairs=[frozenset(c) for c in combinations(S,2)]; quads=[frozenset(c) for c in combinations(S,4)]
def pm(A,B,sub):
    G=nx.Graph(); G.add_nodes_from((0,a) for a in A); G.add_nodes_from((1,b) for b in B)
    G.add_edges_from(((0,a),(1,b)) for a in A for b in B if sub(a,b))
    return len(nx.bipartite.maximum_matching(G,top_nodes=[(0,a) for a in A]))//2==min(len(A),len(B))
cnt={}
good=[]
for F in combinations(trip,5):
    rest=[t for t in trip if t not in F]
    p=pm(pairs,rest,lambda a,b:a<b); q=pm(quads,rest,lambda a,b:b<a)
    # five distinct singles and five distinct cosingles
    s=pm(F,[frozenset([i]) for i in S],lambda t,i:i<t); c=pm(F,[frozenset([i]) for i in S],lambda t,i:not i<t)
    cnt[p,q,s,c]=cnt.get((p,q,s,c),0)+1
    if p and q: good.append(F)
print(cnt,len(good))
# canonical
def canon(F): return min(tuple(sorted(tuple(sorted(g[x] for x in t)) for t in F)) for g in permutations(S))
seen={}
for F in good:
    fs=frozenset(F)
    if fs in seen: continue
    orb=set(frozenset(frozenset(g[x] for x in t) for t in F) for g in permutations(S))
    for o in orb: seen[o]=F
    print([''.join(map(str,sorted(t))) for t in F],len(orb))
