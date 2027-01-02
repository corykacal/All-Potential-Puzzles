import sys,random,time
sys.path.insert(0,'lab')
from median_bars import *
def rtree(n,r): return graph([(i,r.randrange(i)) for i in range(1,n)],n)
def hull(d,S):
    n=len(d);S=set(S)
    while True:
        T=set(S)
        for u in S:
            for v in S:
                T|={w for w in range(n) if d[u][w]+d[w][v]==d[u][v]}
        if T==S:return S
        S=T
def rmedian(n,r,spread=3):
    adj=[set()]
    while len(adj)<n:
        d=distances(adj)
        C=sorted(hull(d,[r.randrange(len(adj)) for _ in range(r.choice([1]*spread+[2,2,3]))]))
        m=len(adj);new={c:m+i for i,c in enumerate(C)}
        adj+= [set() for _ in C]
        for c in C:
            adj[c].add(new[c]);adj[new[c]].add(c)
            for e in C:
                if e in adj[c]: adj[new[c]].add(new[e])
    return adj
r=random.Random(1)
t=time.time()
cnt={}
for k in range(300):
    adj=rtree(r.randrange(2,14),r)
    D=max(map(len,adj))
    assert not_median(adj) is None
    H,bars,con=compile_graph(adj)
    L=sum(len(a)==1 for a in adj)
    assert len(bars)==(L+1)//2
    assert gives_back(adj,H,bars,con)
    f=crossing_bars(H,2)
    assert (f is not None)==(D<=4),(D,f)
    if f:
        b,side=f; c=contact_list(H,b)
        assert all(side[x[0]]!=side[x[3]] for x in c) and gives_back(adj,H,b,c)
        cnt[len(b)-len(bars)]=cnt.get(len(b)-len(bars),0)+1
    H,b,side,plan=tree_machine(adj)
    tops,cc=with_relays(H,b,side,plan)
    if len(adj)<10: assert exact(adj,H,b,tops,cc),(adj,)
    assert len(plan)<=2
print('trees ok',cnt,time.time()-t)
cnt={}
for k in range(300):
    adj=rmedian(r.randrange(4,26),r)
    assert not_median(adj) is None
    H,bars,con=compile_graph(adj)
    assert gives_back(adj,H,bars,con)
    for c in con:
        assert not gives_back(adj,H,bars,[x for x in con if x!=c])
    if len(H)<=24:
        f=crossing_bars(H,2)
        key=None if f is None else len(f[0])-len(bars)
        if f:
            b,side=f; c=contact_list(H,b)
            assert all(side[x[0]]!=side[x[3]] for x in c) and gives_back(adj,H,b,c)
        cnt[key]=cnt.get(key,0)+1
print('medians ok',cnt,time.time()-t)
