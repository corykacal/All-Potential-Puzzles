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
