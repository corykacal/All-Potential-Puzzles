import pickle,sys,itertools,random,time
from pysat.solvers import Cadical153, Glucose4
import networkx as nx
from a import cs,possible,hmap,betti,faces
_,Nl,C=pickle.load(open("d.pkl","rb"))
N=set(Nl);S=set(cs)
k=int(sys.argv[1]); random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 0)
ix={c:i for i,c in enumerate(cs)}
inc=lambda a,b:a&~b==0
lower={c:[c&~(1<<i) for i in range(len(faces)) if c>>i&1 and c&~(1<<i) in S] for c in cs}
upper={c:[c|(1<<i) for i in range(len(faces)) if not c>>i&1 and c|(1<<i) in S] for c in cs}
E=[(K,L) for K in cs for L in cs if not inc(K,L) and (K,L) not in N]
Es=set(E)
# ---- functor oracle
F=Cadical153() ; nv=0
def new():
    global nv; nv+=1; return nv
sel={e:new() for e in E}
TRUE=new();F.add_clause([TRUE])
M={}
def mat(K,L,d):
    """matrix as rows x cols of literals or 0/1 constants"""
    if (K,L,d) in M: return M[K,L,d]
    a,b=betti(K,d),betti(L,d)
    if inc(K,L):
        cols=hmap(K,L,d)
        m=[[TRUE if cols[j]>>i&1 else -TRUE for j in range(a)] for i in range(b)]
    else: m=[[new() for j in range(a)] for i in range(b)]
    M[K,L,d]=m;return m
def andl(x,y):
    if x==-TRUE or y==-TRUE: return -TRUE
    if x==TRUE: return y
    if y==TRUE: return x
    z=new();F.add_clause([-z,x]);F.add_clause([-z,y]);F.add_clause([z,-x,-y]);return z
def xorzero(ls,cond):
    """cond (list of literals true) -> xor of ls =0"""
    par=0;vs=[]
    for l in ls:
        if l==TRUE: par^=1
        elif l==-TRUE: pass
        else: vs.append(l)
    pre=[-c for c in cond]
    assert len(vs)<=5
    for s in itertools.product([0,1],repeat=len(vs)):
        if (sum(s)+par)%2==1: # forbidden assignment vs=s
            F.add_clause(pre+[(-v if b else v) for v,b in zip(vs,s)])
def compose(K,L,Mm,cond):
    # M(K->M)=M(L->M)M(K->L)
    for d in range(3):
        a,b,c=betti(K,d),betti(L,d),betti(Mm,d)
        if a==0 or c==0: continue
        f,g,h=mat(K,L,d),mat(L,Mm,d),mat(K,Mm,d)
        for i in range(c):
            for j in range(a):
                xorzero([h[i][j]]+[andl(g[i][t],f[t][j]) for t in range(b)],cond)
done=set()
for (K,L) in E:
    c=[sel[K,L]]
    for k0 in lower[K]:
        if not inc(k0,L): F.add_clause([-sel[K,L],sel[k0,L]])
        compose(k0,K,L,c)
    for l0 in upper[L]:
        if not inc(K,l0): F.add_clause([-sel[K,L],sel[K,l0]])
        compose(K,L,l0,c)
print("oracle built",len(E),nv,flush=True)
def addquad(K,L,Mm):
    if (K,L,Mm) in done: return False
    done.add((K,L,Mm))
    c=[sel[K,L],sel[L,Mm]]
    if inc(K,Mm): pass
    elif (K,Mm) in N: F.add_clause([-c[0],-c[1]]);return True
    else: F.add_clause([-c[0],-c[1],sel[K,Mm]])
    compose(K,L,Mm,c);return True
def oracle(Q):
    """Q: list of extras (closed). returns None if functor ok else core list"""
    below={}
    ass=[sel[e] for e in Q]
    Qs=set(Q)
    succ={}
    for K,L in Q: succ.setdefault(K,[]).append(L)
    while True:
        if not F.solve(assumptions=ass):
            core=F.get_core(); inv={sel[e]:e for e in Q}
            return [inv[c] for c in core]
        mod=F.get_model(); val=lambda l:(mod[abs(l)-1]>0)==(l>0) if abs(l)<=len(mod) else False
        bad=0
        for K in succ:
            for L in succ[K]:
                for Mm in succ.get(L,()):
                    if (K,L,Mm) in done: continue
                    ok=True
                    for d in range(3):
                        a,b,c=betti(K,d),betti(L,d),betti(Mm,d)
                        if a==0 or c==0: continue
                        f,g,h=mat(K,L,d),mat(L,Mm,d),mat(K,Mm,d)
                        for i in range(c):
                            for j in range(a):
                                if (val(h[i][j])+sum(val(g[i][t]) and val(f[t][j]) for t in range(b)))%2: ok=False
                    if not ok: 
                        addquad(K,L,Mm);bad+=1
                        if bad>200: break
                if bad>200: break
            if bad>200: break
        if not bad: return None
def closure(R):
    R=set(R);st=list(R)
    while st:
        K,L=st.pop()
        nxt=[(k0,L) for k0 in lower[K]]+[(K,l0) for l0 in upper[L]]
        for K2,L2 in list(R):
            if L2==K: nxt.append((K2,L))
            if K2==L: nxt.append((K,L2))
        for e in nxt:
            if inc(*e) or e in R: continue
            if e in N: return None
            R.add(e);st.append(e)
    return list(R)
def obstructed(R):
    c=closure(R)
    if c is None: return True
    return oracle(c) is not None
def minimize(R):
    R=list(R)
    # drop implied ones first
    R=[e for e in R if not any(x!=e and inc(e[0],x[0]) and inc(x[1],e[1]) for x in R)]
    assert obstructed(R)
    i=0
    while i<len(R):
        T=R[:i]+R[i+1:]
        if T and obstructed(T): R=T
        else: i+=1
    ch=True
    while ch:
        ch=False
        for i,(K,L) in enumerate(R):
            for e in [(k0,L) for k0 in lower[K]]+[(K,l0) for l0 in upper[L]]:
                T=R[:i]+R[i+1:]+([] if inc(*e) else [e])
                if T and obstructed(T): R=T;ch=True;break
            if ch:break
    return R
def nm(c):
    fs=[faces[i] for i in range(len(faces)) if c>>i&1]
    mx=[f for f in fs if not any(g!=f and g&f==f for g in fs)]
    return "{"+",".join("".join(str(b+1) for b in range(2) if f>>b&1) for f in mx)+"}"
perms=list(itertools.permutations(range(2)))
pf=[]
for p in perms:
    t=[]
    for f in faces:
        g=sum(1<<p[b] for b in range(2) if f>>b&1); t.append(faces.index(g))
    pf.append(t)
def act(t,c): return sum(1<<t[i] for i in range(len(faces)) if c>>i&1)
# ---- colouring
s=Cadical153()
P=[];pid={}
var={};nx_=0
def addpair(e):
    global nx_
    if e in pid: return
    pid[e]=len(P);P.append(e)
    for c in range(k): nx_+=1;var[e,c]=nx_
    for q in P[:-1]:
        if inc(e[0],q[1]) and inc(q[0],e[1]):
            for c in range(k): s.add_clause([-var[e,c],-var[q,c]])
def need(R):
    for t in pf:
        T=[(act(t,K),act(t,L)) for K,L in R]
        for e in T: addpair(e)
        s.add_clause([var[e,c] for e in T for c in range(k)])
for e in C: addpair(e); s.add_clause([var[e,c] for c in range(k)])
def linext(rev):
    """linear extension containing inclusion and L<K for (K,L) in rev, heuristically reversing extras"""
    G=nx.DiGraph();G.add_nodes_from(cs)
    for c in cs:
        for u in upper[c]: G.add_edge(c,u)
    for K,L in rev: G.add_edge(L,K)
    indeg=dict(G.in_degree());av=[c for c in cs if indeg[c]==0];out=[]
    while av:
        random.shuffle(av)
        x=av.pop();out.append(x)
        for y in G.successors(x):
            indeg[y]-=1
            if indeg[y]==0: av.append(y)
    assert len(out)==len(cs)
    return out
def colour():
    while True:
        if not s.solve(): return None
        mod=s.get_model();res=[];bad=False
        for c in range(k):
            Sx=[e for e in P if mod[var[e,c]-1]>0]
            H=nx.DiGraph();H.add_nodes_from(Sx)
            H.add_edges_from((p,q) for p in Sx for q in Sx if p!=q and inc(p[0],q[1]))
            for scc in nx.strongly_connected_components(H):
                if len(scc)<2: continue
                sub=H.subgraph(scc)
                for a in list(scc):
                    best=None
                    for b in sub.successors(a):
                        PP=nx.shortest_path(sub,b,a)
                        if best is None or len(PP)<len(best): best=PP
                    for cc in range(k): s.add_clause([-var[p,cc] for p in best])
                    bad=True
            res.append(Sx)
        if not bad: return res
if __name__=="__main__":
    it=0;t0=time.time();seen={}
    while True:
        res=colour()
        if res is None: print("NO",k,"colouring; iterations",it,"time",time.time()-t0);break
        pos=[]
        for Sx in res:
            o=linext(Sx);pos.append({c:i for i,c in enumerate(o)})
        # try improve: pick reversals of extras
        Q=[e for e in E if all(p[e[0]]<p[e[1]] for p in pos)]
        core=oracle(Q)
        if core is None:
            print("FUNCTOR FOUND",len(Q),it,time.time()-t0);pickle.dump(([sorted(cs,key=lambda c:p[c]) for p in pos],Q),open("found%d.pkl"%k,"wb"));break
        R=minimize(core)
        key=min(tuple(sorted((act(t,K),act(t,L)) for K,L in R)) for t in pf)
        new_=key not in seen; seen[key]=1
        need(R);it+=1
        print(it,round(time.time()-t0,1),"Q",len(Q),"core",len(core),"min",len(R),"; ".join(nm(K)+"<="+nm(L) for K,L in R),"" if new_ else "REPEAT",flush=True)
