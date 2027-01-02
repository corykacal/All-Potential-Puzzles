"""graph part, bridge rule, gates on bases of four switches"""
from pr import *
import random,time
from collections import Counter
random.seed(9)
def cubes_of(R):
    S=set(R);n=len(next(iter(R)));out=set()
    for v in S:
        for r in range(n+1):
            for T in combinations([i for i in range(n) if v[i]==0],r):
                c=frozenset(tuple(1 if i in T and b[T.index(i)] else v[i] for i in range(n)) for b in product((0,1),repeat=r))
                if c<=S: out.add(c)
    return out
def gm(R,Y,e,F):
    n=len(next(iter(R)));bad={}
    for i in range(n):
        for y in range(Y):
            for a in(0,1):
                if all(v[i]!=a for v in F[y]): bad.setdefault((i,n),set()).add((a,y))
    return M([(2,path(2))]*n+[(Y,e)],bad,[[0,1]]*n)
def istree(W,e):
    if not W: return False
    s=[x for x in e if x[0] in W and x[1] in W]
    return len(s)==len(W)-1 and comps(W,lambda v:[a if b==v else b for a,b in s if v in(a,b)])[0]==1
C3=sorted(cubes_of(list(product((0,1),repeat=3))),key=sorted);C4=sorted(cubes_of(list(product((0,1),repeat=4))),key=sorted)
def trial(Y,e,F):
    R=set().union(*F)
    if not all(istree([y for y in range(Y) if c<=F[y]],e) for c in cubes_of(R)): return False
    m=gm(R,Y,e,F);assert exact(m,R)
    km,lm,bm=mb1(m);k,l,b=rb1(R);assert k==km and all(bm[lm[p]]==b[l[m.show(p)]] for p in m.poses);assert corner(R) is None
    return True
ok=0
for Y in(1,2,3):
    pr_=list(combinations(range(Y),2))
    for F in product(C3,repeat=Y):
        for r in range(len(pr_)+1):
            for e in combinations(pr_,r): ok+=trial(Y,list(e),F)
print('graph part, three switches, up to three places: good',ok,flush=True)
T=time.time();o2=0;loops=0
while time.time()-T<60:
    # walk of cubes round a closed or open chain
    C=random.choice((C3,C4,C4));Y=random.randint(4,9);F=[random.choice(C)]
    while len(F)<Y: F.append(random.choice([c for c in C if c&F[-1]]))
    e=[(i,i+1) for i in range(Y-1)]
    if random.random()<.7:
        if F[-1]&F[0]: e.append((0,Y-1))
    if trial(Y,e,F): o2+=1;loops+=len(e)==Y
print('random chains and rings good',o2,'rings',loops)
ring_=['000','100','110','111','011','001'];R=[]
for a in product('01',repeat=2):
    for i,w in enumerate(ring_):
        if a[0]=='1' and i>2: continue
        if a[1]=='1' and i==1: continue
        if a==('1','1') and i!=2: continue
        R.append(tuple(map(int,''.join(a)+w)))
sq=[c for c in cubes_of(R) if len(c)==4];big=[c for c in cubes_of(R) if len(c)>4]
V=sq;e=[(i,j) for i,j in combinations(range(7),2) if V[i]&V[j]]
print('ring example settings',len(R),'squares',len(sq),'bigger',len(big),'edges',len(e),Counter(x for y in e for x in y).values(),'good',trial(7,e,V),'b1',rb1(R)[2])
# bridge rule
A,B,C,D='01100','00101','00011','01010'
base=[A,'01101',B,'01110','01111','00111',D,'01011',C,'10101','10100','10000','10010','11010']
X=[A,'01101',B,'10101','10100','10000','10010','11010',D,'01011',C];Yy=[A,'01110',D,'11010','10010','10000','10100','10101',B,'00111',C]
R=[tuple(map(int,r)) for r in [b+'00' for b in base]+[b+'10' for b in X]+[b+'01' for b in Yy]+[A+'11',C+'11']]
S=set(R);N=4;cut=(tuple(map(int,'10100')),tuple(map(int,'10000')))
def lift(v,k):
    for i in range(7):
        w=v[:i]+(1-v[i],)+v[i+1:]
        if w in S:
            d=(1 if (v[:5],w[:5])==cut else -1 if (w[:5],v[:5])==cut else 0)
            if -N<=k+d<=N: yield i,(w,k+d)
def wallsof(i):
    Vx=[(v,k) for v in R for k in range(-N,N+1) if v[i]==0 and v[:i]+(1,)+v[i+1:] in S]
    k,l=comps(Vx,lambda p:(q for j,q in lift(*p) if j!=i and q[0][:i]+(1,)+q[0][i+1:] in S and q in VS[i]))
    W=[set() for _ in range(k)]
    for p in Vx: W[l[p]].add(p)
    return W
VS={i:{(v,k) for v in R for k in range(-N,N+1) if v[i]==0 and v[:i]+(1,)+v[i+1:] in S} for i in(5,6)}
Hs,Ks=wallsof(5),wallsof(6)
Hs=[h for h in Hs if len({v for v,_ in h})==len({v for v in R if v[5]==0 and v[:5]+(1,)+v[6:] in S})]
H=min((h for h in Hs),key=lambda h:sum(abs(k) for _,k in h))
c6=lambda K:any((v[:5]+(1,)+v[6:],k) in VS[6] for v,k in H if (v,k) in K)
t6=lambda K:any((v,k) in K for v,k in H)
for K in sorted(Ks,key=lambda K:min(k for _,k in K)): 
    if t6(K): print('wall of gate y, shift',sorted({k for v,k in K if v[:5]==tuple(map(int,A))}),'meets at',len([1 for p in H if p in K]),'settings, crosses',c6(K))
# random exact machines for the bridge rule with one hidden part: never as few loops as the rule
CB=sorted(cubes_of(R),key=sorted);T=time.time();h=Counter();tr=0
while time.time()-T<90:
    Y=random.randint(8,30);F=[random.choice([c for c in CB if len(c)>1]) for _ in range(Y)]
    cov=set().union(*F)
    F+= [c for c in CB if len(c)==2 and not any(c<=f for f in F)];Y=len(F)
    e=set()
    # join places over each setting into a tree at random
    par=None
    for c in sorted(CB,key=lambda c:(-len(c),random.random())):
        W=[y for y in range(Y) if c<=F[y]]
        while True:
            k,l=comps(W,lambda v:[a if b==v else b for a,b in e if v in(a,b) and (a if b==v else b) in W])
            if k<=1: break
            a=random.choice([w for w in W if l[w]==0]);b=random.choice([w for w in W if l[w]==1]);e.add((min(a,b),max(a,b)))
    m=gm(R,Y,sorted(e),F);tr+=1
    if exact(m,R): h[mb1(m)[2][0]]+=1
print('bridge rule, random exact machines by first Betti number',sorted(h.items())[:6],'of',tr)
