import random,time,sys
from t1 import solve,randreg
import networkx as nx
def canon(n,arcs):
    G=nx.DiGraph(); G.add_nodes_from(range(n)); G.add_edges_from(arcs)
    return nx.weisfeiler_lehman_graph_hash(G.to_undirected(),iterations=3)+nx.weisfeiler_lehman_graph_hash(G,iterations=4)
def score(n,S,wd,wt):
    dig=sum((j,i) in S for i,j in S)/2
    adj=[set() for _ in range(n)]
    for i,j in S: adj[i].add(j);adj[j].add(i)
    tri=sum(len(adj[i]&adj[j]) for i,j in S)
    return wd*dig+wt*tri
rng=random.Random(int(sys.argv[2])); n=int(sys.argv[1]); T=float(sys.argv[3])
t0=time.time(); seen={}; tot=0;bad={}
S=set(randreg(n,3,rng))
import math
wd,wt=1.0,0.5
sc=score(n,S,wd,wt)
it=0
while time.time()-t0<T:
    it+=1
    if it%400==0: wd=rng.choice([-1,0,1,2,3]); wt=rng.choice([0,0.2,0.5,1]); sc=score(n,S,wd,wt)
    (a,b),(c,d)=rng.sample(sorted(S),2)
    if a==d or c==b or (a,d) in S or (c,b) in S: continue
    N=(S-{(a,b),(c,d)})|{(a,d),(c,b)}
    s2=score(n,N,wd,wt)
    if s2>=sc or rng.random()<math.exp(s2-sc):
        S,sc=N,s2
        G=nx.Graph(list(S))
        if not nx.is_connected(G): continue
        h=canon(n,S)
        if h in seen: continue
        seen[h]=1
        if solve(n,sorted(S)) is None: bad[h]=sorted(S)
print(n,"distinct",len(seen),"bad",len(bad))
for b in bad.values():
    print([[j for i,j in b if i==v] for v in range(n)])
