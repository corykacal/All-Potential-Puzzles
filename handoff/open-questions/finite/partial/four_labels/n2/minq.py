import pickle,sys,random,time,os
os.chdir(sys.argv[3] if len(sys.argv)>3 else '.')
sys.path.insert(0,'.')
sys.argv=[sys.argv[0],sys.argv[1],sys.argv[2]]
from cegar import *
import cegar
# greedy: reverse as many maximal extras as possible
t0=time.time()
def revset(res):
    """extras reversed for sure by closure of each colour"""
    out=set()
    for Sx in res:
        # L<K for (K,L) in Sx, closure with inclusion: x<y iff inc or x<=L, K<=y chain
        # compute reach among Sx
        pass
def Qof(res,tries=1):
    pos=[]
    for Sx in res:
        o=linext(Sx);pos.append({c:i for i,c in enumerate(o)})
    return [e for e in E if all(p[e[0]]<p[e[1]] for p in pos)],pos
best=None
fixed=[]  # assumptions literal: selector for needing e
res=colour()
Q,pos=Qof(res)
need_=set()
fail=set()
hardest=lambda Q:[e for e in Q if not any((k0,e[1]) in Qs for k0 in lower[e[0]]) and not any((e[0],l0) in Qs for l0 in upper[e[1]])]
while time.time()-t0<float(os.environ.get("T","60")):
    Qs=set(Q)-fail
    if not Qs: break
    # choose a random element of Q, hardest to reverse = K minimal, L maximal
    H=hardest(Qs)
    # adopt all currently reversed extras? keep only monotone requirement: everything reversed so far stays reversed
    e=random.choice(H)
    # require all non-Q extras remain reversed (critical ones)
    R=[x for x in E if x not in set(Q)]
    Rs=set(R)
    crit=[x for x in R if not any((k0,x[1]) in Rs for k0 in lower[x[0]]) and not any((x[0],l0) in Rs for l0 in upper[x[1]])]
    for x in crit: addpair(x)
    for x in crit:
        if x not in need_: need_.add(x); s.add_clause([var[x,c] for c in range(k)])
    addpair(e)
    a=cegar.nx_=cegar.nx_+1
    s.add_clause([-a]+[var[e,c] for c in range(k)])
    # colour with assumption
    def col():
        while True:
            if not s.solve(assumptions=[a]): return None
            mod=s.get_model();res=[];bad=False
            for c in range(k):
                Sx=[x for x in P if mod[var[x,c]-1]>0]
                G=nx.DiGraph();G.add_nodes_from(Sx)
                G.add_edges_from((p,q) for p in Sx for q in Sx if p!=q and inc(p[0],q[1]))
                for scc in nx.strongly_connected_components(G):
                    if len(scc)<2: continue
                    sub=G.subgraph(scc)
                    for v in list(scc):
                        b_=None
                        for b in sub.successors(v):
                            PP=nx.shortest_path(sub,b,v)
                            if b_ is None or len(PP)<len(b_): b_=PP
                        for cc in range(k): s.add_clause([-var[p,cc] for p in b_])
                        bad=True
                res.append(Sx)
            if not bad: return res
    r=col()
    if r is None:
        fail.add(e);s.add_clause([-a]);continue
    need_.add(e);s.add_clause([a])
    Q2,pos2=Qof(r)
    assert set(Q2)<=set(Q)
    Q,pos=Q2,pos2
    print(len(Q),len(fail),len(P),round(time.time()-t0),flush=True)
Qs=set(Q)
print("final",len(Q),"irreversible",len(fail),"functor",oracle(Q) is None)
for e in Q:
    # generators: K maximal, L minimal
    if not any((k1,e[1]) in Qs for k1 in upper[e[0]]) and not any((e[0],l1) in Qs for l1 in lower[e[1]]): print(nm(e[0]),"<=",nm(e[1]))
pickle.dump(([sorted(cs,key=lambda c:p[c]) for p in pos],Q),open("minq_%s_%s.pkl"%(sys.argv[1],sys.argv[2]),"wb"))
