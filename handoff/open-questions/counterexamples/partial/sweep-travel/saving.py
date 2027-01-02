import itertools, random
from prices_core import undirected_best_bad, dists, INF, min_reversals
def formula(n,B):
    L=n-1;h=B//2
    return 0 if B==0 else h*L+(L-1+B)//2 if B%2==0 else (h+1)*L+h
def local(n,E,B):
    p=[-INF]*n;p[0]=0
    for v in range(n):
        for a,b,w in E:
            if a==v: p[b]=max(p[b],p[a]+(B-w)//2+1)
    return B+p[n-1]
def exact(n,E,B,ub):
    for pt in range(1-B,ub-B+1):
        rng=range(-n*B-1,ub+2)
        for q in itertools.product(rng,repeat=n-2):
            p=(0,)+q+(pt,)
            c=[w+p[b]-p[a] for a,b,w in E]
            if min(c)<=0: continue
            if undirected_best_bad(n,E,c,B,p,True)>B: return B+pt
    return None
def good(n,E,B):
    ds,dt=dists(n,E)
    return ds[n-1]<=B and all(ds[v]<INF and dt[v]<INF for v in range(n))
for n,B in [(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(3,5),(4,1),(4,2)]:
    pairs=list(itertools.combinations(range(n),2)); best=-1;cnt=0
    for ws in itertools.product([None]+list(range(B+1)),repeat=len(pairs)):
        E=[(a,b,w) for (a,b),w in zip(pairs,ws) if w is not None]
        if not E or not good(n,E,B): continue
        if n==4 and B==2 and random.random()>.25: continue
        cnt+=1; L=local(n,E,B)
        # skip when even the smallest thinkable cap cannot beat best
        x=exact(n,E,B,L); best=max(best,L-x)
    print(n,B,'max saving',best,'formula',formula(n,B),cnt)
random.seed(3)
for n,B in [(3,2),(3,3),(4,1)]:
    pairs=list(itertools.combinations(range(n),2)); best=-1
    for _ in range(600):
        E=[random.choice(pairs)+(random.randint(0,B),) for _ in range(random.randint(n-1,7))]
        if not good(n,E,B): continue
        L=local(n,E,B); best=max(best,L-exact(n,E,B,L)); assert best<=formula(n,B)
    print('parallel rows',n,B,best)
# many reversals, structured
mx={}
for _ in range(60000):
    B=random.randint(2,10); k=random.randint(2,6); n=k+3
    E=[(i,i+1,random.choice([0,0,0,0,1])) for i in range(1,n-2)]
    E+=[(0,n-2,random.choice([0,0,1])),(1,n-1,random.choice([0,0,1])),(0,1,random.randint(0,B)),(n-2,n-1,random.randint(0,B))]
    for _ in range(random.randint(0,3)):
        a,b=sorted(random.sample(range(n),2)); E.append((a,b,random.randint(0,B)))
    p=[i if random.random()<.8 else i+random.choice((-1,1)) for i in range(n)]; p[0]=0
    c=[w+p[b]-p[a] for a,b,w in E]
    if min(c)<=0: continue
    r=min_reversals(n,E,c,B+p[n-1],mx=12)
    if r:
        ds,dt=dists(n,E); q=sum(1 for x in range(n) if ds[x]+dt[x]>B+1)
        assert r<=1+q and (r==1 or n>=r+3); mx[r]=mx.get(r,0)+1
print(mx)
