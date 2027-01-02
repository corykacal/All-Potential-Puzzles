import pickle,random,sys,networkx as nx
from pysat.solvers import Cadical153
from a import faces
cs,N,C=pickle.load(open("d.pkl","rb"))
k=4
inc=lambda a,b:a&~b==0
def nm(c):
    fs=[faces[i] for i in range(len(faces)) if c>>i&1]
    mx=[f for f in fs if not any(g!=f and g&f==f for g in fs)]
    return "{"+",".join("".join(str(b+1) for b in range(4) if f>>b&1) for f in mx)+"}"
cyc=[]
def col(P):
    P=sorted(P);S=set(P)
    s=Cadical153();v={(p,c):1+i*k+c for i,p in enumerate(P) for c in range(k)}
    for p in P: s.add_clause([v[p,c] for c in range(k)])
    def addc(y):
        for c in range(k): s.add_clause([-v[p,c] for p in y])
    for i,p in enumerate(P):
        for q in P[:i]:
            if inc(p[0],q[1]) and inc(q[0],p[1]): addc((p,q))
    for y in cyc:
        if all(p in S for p in y): addc(y)
    while s.solve():
        m=set(x for x in s.get_model() if x>0);bad=False
        for c in range(k):
            A=[p for p in P if v[p,c] in m]
            H=nx.DiGraph();H.add_nodes_from(A);H.add_edges_from((p,q) for p in A for q in A if p!=q and inc(p[0],q[1]))
            for scc in nx.strongly_connected_components(H):
                if len(scc)<2: continue
                sub=H.subgraph(scc);best=None
                for a in scc:
                    for b in sub.successors(a):
                        pp=nx.shortest_path(sub,b,a)
                        if best is None or len(pp)<len(best): best=pp
                cyc.append(tuple(best));addc(best);bad=True
        if not bad: return [[p for p in P if v[p,c] in m] for c in range(k)]
    return None
best=None
import time;t0=time.time()
while time.time()-t0<40:
    P=list(C);random.shuffle(P)
    for p in list(P):
        Q=[x for x in P if x!=p]
        if col(Q) is None: P=Q
    if best is None or len(P)<len(best): best=P;print(len(P),flush=True)
for p in sorted(best): print(nm(p[0]),"!<=",nm(p[1]))
used=[y for y in set(cyc) if len(y)>2 and all(p in best for p in y)];print("long cycles in core",len(used))
pickle.dump(best,open("core4.pkl","wb"))
