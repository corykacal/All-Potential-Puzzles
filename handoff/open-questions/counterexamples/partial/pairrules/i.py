from pr import *
import random,time,sys
sys.path.insert(0,'lab');sys.dont_write_bytecode=True
import pair_gates as pg
random.seed(2)
t2=(2,path(2))
def conv(g): return M([(k,path(k)) for k in g.sizes],g.studs,[[int(a>=c) for a in range(g.sizes[i])] for i,c in enumerate(g.cuts)])
cnt=0;T=time.time()
while time.time()-T<40:
    n=random.choice((2,3,3,4,5));V=list(product((0,1),repeat=n));cl=[]
    for _ in range(random.randint(0,3 if n<5 else 2)):
        w=random.randint(1,n);cl.append([random.choice((1,-1))*(i+1) for i in random.sample(range(n),w)])
    R=[v for v in V if all(any((v[abs(c)-1]==1)==(c>0) for c in k) for k in cl)]
    g=pg.clause_machine(n,cl);assert len(g.sizes)==n+sum(-(-2*len(c)//3) for c in cl if len(c)>2) and max(g.sizes)<=(3 if all(len(c)<4 for c in cl) else 6)
    if sum(len(c)>2 for c in cl)>2: continue
    assert exact(conv(g),R),cl;cnt+=1
print('clause machines exact',cnt)
# two places everywhere: majority and one wall per piece
T=time.time();c=0
while time.time()-T<30:
    n=random.randint(2,4);h=random.randint(0,3);N=n+h;bad={}
    for i,j in combinations(range(N),2):
        for a in(0,1):
            for b in(0,1):
                if random.random()<.12: bad.setdefault((i,j),set()).add((a,b))
    m=M([t2]*N,bad,[[0,1]]*n);R=sorted({m.show(p) for p in m.poses})
    if not R or not exact(m,R): continue
    S=set(R);c+=1
    assert all(tuple(int(sum(t)>1) for t in zip(x,y,z)) in S for x,y,z in combinations(R,3))
    f=rule_steps(R);_,lab=comps(R,lambda v:(w for _,w in f(v)))
    for i in range(n):
        W=[v for v in R if v[i]==0 and v[:i]+(1,)+v[i+1:] in S];k,l=comps(W,lambda v:(w for j,w in f(v) if j!=i and w in W))
        assert k==len({lab[v] for v in W})
print('exact machines with two places everywhere',c)
# theorem 3: one more bar
def bfs(k,rule,s,g):
    d={s:0};q=[s]
    for x in q:
        if x==g: return d[x]
        for i in range(len(k)):
            for e in(-1,1):
                y=x[:i]+(x[i]+e,)+x[i+1:]
                if 0<=y[i]<k[i] and y not in d and rule(y): d[y]=d[x]+1;q.append(y)
for k in(3,4,5,6,7):
    h=(k+1)//2;rule=lambda p:True;s=(0,);g=(2*(h-1),)
    for n in range(1,5 if k<5 else 4):
        d=bfs((k,)*n,rule,s,g);assert d==2*h**n-2;
        def new(r,s,g):
            return lambda p:r(p[:-1]) and not(p[-1]%4==1 and p[:-1]!=g) and not(p[-1]%4==3 and p[:-1]!=s)
        rule,s,g=new(rule,s,g),s+(0,),(g if h%2 else s)+(2*(h-1),)
    print('places',k,'2h^n-2 reached for n up to',n)
