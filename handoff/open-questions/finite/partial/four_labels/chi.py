import pickle,sys,itertools
from pysat.solvers import Cadical153
cs,N,C=pickle.load(open("d.pkl","rb"))
k=int(sys.argv[1])
m=len(C)
# arc p->q if K_p subset L_q : set of pairs reversible by one linear ext iff no directed cycle p->q->... 
arc=[[q for q in range(m) if q!=p and C[p][0]&~C[q][1]==0] for p in range(m)]
e=sum(1 for p in range(m) for q in arc[p] if p<q and p in arc[q])
print("2-cycle edges",e)
import networkx as nx
G=nx.Graph();G.add_nodes_from(range(m))
for p in range(m):
    for q in arc[p]:
        if p in arc[q]: G.add_edge(p,q)
w=max(nx.find_cliques(G),key=len);print("clique",len(w))
s=Cadical153()
v=lambda p,c:1+p*k+c
for p in range(m): s.add_clause([v(p,c) for c in range(k)])
for p,q in G.edges:
    for c in range(k): s.add_clause([-v(p,c),-v(q,c)])
for c,p in enumerate(w[:k]): s.add_clause([v(p,c)])
it=0
while True:
    if not s.solve(): print("UNSAT",k,"after",it);break
    M=set(x for x in s.get_model() if x>0)
    bad=False
    for c in range(k):
        S=[p for p in range(m) if v(p,c) in M]
        H=nx.DiGraph();H.add_nodes_from(S);H.add_edges_from((p,q) for p in S for q in arc[p] if q in S)
        for scc in nx.strongly_connected_components(H):
            if len(scc)<2: continue
            # shortest cycle thru each
            sub=H.subgraph(scc)
            for a in scc:
                best=None
                for b in sub.successors(a):
                    P=nx.shortest_path(sub,b,a)
                    if best is None or len(P)<len(best): best=P
                for cc in range(k): s.add_clause([-v(p,cc) for p in best])
                bad=True
    it+=1
    if not bad:
        print("SAT",k,it)
        pickle.dump([[p for p in range(m) if v(p,c) in M] for c in range(k)],open("sol%d.pkl"%k,"wb"));break
