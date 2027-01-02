import random, itertools, heapq
INF=10**9
def undirected_best_bad(n,E,c,B,p,firsthit,revcap=None):
    """least residual of a walk s->t with >=1 backward use, and least number of backward uses among walks with residual<=B"""
    s,t=0,n-1
    # state (v,flag) min physical cost
    D={(s,0):0};h=[(0,s,0)]
    adj=[[] for _ in range(n)]
    for i,(u,v,w) in enumerate(E):
        adj[u].append((v,c[i],0)); adj[v].append((u,c[i],1))
    while h:
        d,x,f=heapq.heappop(h)
        if D[(x,f)]<d: continue
        if firsthit and x==t: continue
        for y,cc,b in adj[x]:
            k=(y,f|b)
            if D.get(k,INF)>d+cc: D[k]=d+cc; heapq.heappush(h,(d+cc,y,f|b))
    return D.get((t,1),INF)-p[t] if D.get((t,1),INF)<INF else INF
def min_reversals(n,E,c,cap,firsthit=True,mx=8):
    # min cost with exactly k reversals, layered
    s,t=0,n-1
    order=range(n)
    cur=[INF]*n; cur[s]=0
    res=[]
    for k in range(mx+1):
        for u in order:
            if firsthit and u==t: continue
            for i,(a,b,w) in enumerate(E):
                if a==u and cur[u]+c[i]<cur[b]: cur[b]=cur[u]+c[i]
        if k>0 and cur[t]<=cap: return k
        nx=[INF]*n
        for i,(a,b,w) in enumerate(E):
            if firsthit and b==t: continue
            if cur[b]+c[i]<nx[a]: nx[a]=cur[b]+c[i]
        cur=nx
    return None
def dists(n,E):
    ds=[INF]*n; ds[0]=0
    for v in range(n):
        for a,b,w in sorted(E):
            if a==v and ds[a]<INF: ds[b]=min(ds[b],ds[a]+w)
    dt=[INF]*n; dt[n-1]=0
    for v in range(n-1,-1,-1):
        for a,b,w in E:
            if a==v and dt[b]<INF: dt[v]=min(dt[v],dt[b]+w)
    return ds,dt
random.seed(1)
st={'many':0,'maxk':0,'thm':0,'fail':0,'cap':0}
for it in range(150000):
    n=random.randint(2,7); B=random.randint(0,7)
    pairs=[(a,b) for a in range(n) for b in range(a+1,n)]
    m=random.randint(1,min(10,len(pairs)+2))
    E=[random.choice(pairs)+(random.choice([0,0,0,random.randint(0,B),max(0,B-1)]),) for _ in range(m)]
    p=[0]+[random.randint(-1,2)+i for i in range(1,n)]
    c=[w+p[b]-p[a] for a,b,w in E]
    if min(c)<=0: continue
    ds,dt=dists(n,E)
    for fh in(True,False):
        bad=undirected_best_bad(n,E,c,B,p,fh)
        # first_reverse formula
        if fh:
            k=min_reversals(n,E,c,B+p[n-1])
            assert (k is not None)==(bad<=B)
            if k:
                # station q count: distance sum > B+1 among all vertices, sharp bound 1+q
                q=sum(1 for x in range(n) if ds[x]+dt[x]>B+1)
                st['many']+=1; st['maxk']=max(st['maxk'],k)
                assert k<=1+q,(n,B,E,p,k,q)
                assert k==1 or n>=k+3,(n,k,E)
        if all(ds[x]+dt[x]<=B+1 for x in range(n)):
            F=[i for i,(a,b,w) in enumerate(E) if not fh or b!=n-1]
            ok=all(ds[E[i][1]]+2*c[i]-E[i][2]+dt[E[i][0]]>=B+1 for i in F)
            assert ok==(bad>B),(fh,n,B,E,p); st['thm']+=1; st['fail']+=not ok
            if ok and F:
                mn=min(ds[E[i][1]]+2*c[i]-E[i][2]+dt[E[i][0]] for i in F); assert mn==bad,(fh,mn,bad,n,B,E,p); st['cap']+=1
print(st)
# five station tradeoff
for q in range(3,9):
    B=2*q-1; E=[(0,1,0),(0,2,0),(1,4,0),(2,4,0),(3,4,0),(1,3,B),(2,3,q)]
    pts=set()
    R=range(-1,3*q+1)
    for pa in R:
      for pb in R:
        for pc in R:
          for pt in range(0,2*q+3):
            p=(0,pa,pb,pc,pt); c=[w+p[b]-p[a] for a,b,w in E]
            if min(c)<=0: continue
            if max(c)>B+3 or B+pt>4*q+2: continue
            if undirected_best_bad(5,E,c,B,p,True)>B: pts.add((max(c),B+pt))
    und=sorted(x for x in pts if not any(y!=x and y[0]<=x[0] and y[1]<=x[1] for y in pts))
    exp=sorted((2*q-1-h,3*q+h) for h in range((q-1)//2+1))
    assert und==exp,(q,und,exp)
    if q==5: print(und)
    if q==6: break
