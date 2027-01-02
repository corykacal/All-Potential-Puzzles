# minimum number of shortest orders with one connected strategy, a by b groups, all cross pairs legal
import itertools, math, sys, time
from ortools.sat.python import cp_model
def formula(a,b): return math.factorial(a-2)*math.factorial(b-2)*((a-1)*(b-1)*(a*b+2*a+2)+min(2*(a-1),a+1+2*(b-a)))
def count_orders(a,b,tri):
    # direct path count; faces: all pure, all pairs, listed mixed triples (sets)
    A=(1<<a)-1; B=((1<<b)-1)<<a; full=A|B
    def legal(s):
        if s==0: return False
        if not s&A or not s&B: return True
        k=bin(s).count('1'); return k==2 or (k==3 and s in tri)
    cur={A:1}
    for _ in range(a+b):
        n={}
        for s,c in cur.items():
            for i in range(a+b):
                t=None
                if i<a and s>>i&1: t=s^(1<<i)
                if i>=a and not s>>i&1: t=s|(1<<i)
                if t is not None and legal(t): n[t]=n.get(t,0)+c
        cur=n
    return cur.get(B,0)
def triples(a,b):
    V=[((1<<i)|(1<<j)|(1<<(a+k)),(i,k),(j,k)) for i,j in itertools.combinations(range(a),2) for k in range(b)]
    H=[((1<<i)|(1<<(a+k))|(1<<(a+l)),(i,k),(i,l)) for i in range(a) for k,l in itertools.combinations(range(b),2)]
    return V,H
def conn(a,b,es):
    p={(i,k):(i,k) for i in range(a) for k in range(b)}
    def f(x):
        while p[x]!=x:x=p[x]
        return x
    c=a*b
    for x,y in es:
        x,y=f(x),f(y)
        if x!=y:p[x]=y;c-=1
    return c==1
for a,b in [(2,2),(2,3),(2,4),(3,3)]:
    V,H=triples(a,b); T=V+H; best=None; n=0
    # adding triples only adds orders, so spanning trees suffice; also check monotone by trying all subsets when small
    R=range(1<<len(T)) if len(T)<=9 else (sum(1<<i for i in c) for c in itertools.combinations(range(len(T)),a*b-1))
    for m in R:
        S=[T[i] for i in range(len(T)) if m>>i&1]
        if conn(a,b,[(x,y) for _,x,y in S]):
            c=count_orders(a,b,{s for s,_,_ in S}); n+=1
            if best is None or c<best: best=c
    print(a,b,'formula',formula(a,b),'direct minimum',best,'connected families',n,flush=True)
def cp(a,b,tl):
    V,H=triples(a,b); M=cp_model.CpModel(); cells=[(i,k) for i in range(a) for k in range(b)]
    idx={c:i for i,c in enumerate(cells)}
    ev=[M.NewBoolVar('') for _ in V]; eh=[M.NewBoolVar('') for _ in H]
    M.Add(sum(ev)+sum(eh)==a*b-1)
    arcs=[]
    for x,(s,p,q) in list(zip(ev,V))+list(zip(eh,H)):
        u=M.NewBoolVar('');w=M.NewBoolVar(''); M.Add(u+w==x); arcs+= [(idx[p],idx[q],u),(idx[q],idx[p],w)]
    # arborescence via circuit-free: order labels
    d=[M.NewIntVar(0,a*b-1,'') for _ in cells]; M.Add(d[0]==0)
    for i in range(1,a*b): M.AddExactlyOne([l for (x,y,l) in arcs if y==i])
    for x,y,l in arcs:
        if y==0: M.Add(l==0)
        else: M.Add(d[y]>=d[x]+1).OnlyEnforceIf(l)
    pr=[]
    for c in cells:
        v=M.NewIntVar(0,a-1,'');h=M.NewIntVar(0,b-1,'');p=M.NewIntVar(0,(a-1)*(b-1),'')
        M.Add(v==sum(x for x,(s,p1,q) in zip(ev,V) if c in(p1,q))); M.Add(h==sum(x for x,(s,p1,q) in zip(eh,H) if c in(p1,q)))
        M.AddMultiplicationEquality(p,[v,h]); pr.append(p)
    # total/( (a-2)!(b-2)!) = sum (a-1+v)(b-1+h)
    nv=sum(ev); M.Minimize((a*b)*(a-1)*(b-1)+2*(b-1)*nv+2*(a-1)*(a*b-1-nv)+sum(pr))
    S=cp_model.CpSolver(); S.parameters.num_workers=1; S.parameters.max_time_in_seconds=tl
    r=S.Solve(M); k=math.factorial(a-2)*math.factorial(b-2)
    return S.StatusName(r),S.ObjectiveValue()*k,S.BestObjectiveBound()*k
for a,b in [(3,3),(3,4),(4,4),(4,5),(3,5)]: print(a,b,'formula',formula(a,b),'integer program',cp(a,b,50),flush=True)
