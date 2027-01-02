import pickle,itertools,networkx as nx
from a import faces
cs,N,C=pickle.load(open("d.pkl","rb"))
def nm(c): 
    fs=[faces[i] for i in range(len(faces)) if c>>i&1]
    mx=[f for f in fs if not any(g!=f and g&f==f for g in fs)]
    return "{"+",".join("".join(str(b+1) for b in range(3) if f>>b&1) for f in mx)+"}"
G=nx.Graph()
inc=lambda a,b:a&~b==0
for p,q in itertools.combinations(C,2):
    if inc(p[0],q[1]) and inc(q[0],p[1]): G.add_edge(p,q)
print(G.number_of_edges(),nx.is_bipartite(G))
# shortest odd cycle
best=None
for s in G:
    # bfs in bipartite double cover
    from collections import deque
    d={(s,0):None};Q=deque([(s,0)])
    while Q:
        x=Q.popleft()
        for y in G[x[0]]:
            z=(y,1-x[1])
            if z not in d: d[z]=x;Q.append(z)
    if (s,1) in d:
        p=[];z=(s,1)
        while z: p.append(z[0]);z=d[z]
        if best is None or len(p)<len(best): best=p
print(len(best)-1)
for K,L in best: print(nm(K),"!<=",nm(L))
for p,q in G.edges: print(nm(p[0]),nm(p[1]),"--",nm(q[0]),nm(q[1]))
