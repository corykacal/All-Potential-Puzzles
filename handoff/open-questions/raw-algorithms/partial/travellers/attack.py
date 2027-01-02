import random, itertools
from collections import deque
def explore(edges,nv,a,b):
    # edges (u,v,p,q); returns dict net->set of (fwd possible,bwd possible) over all reachable outside states
    def reach(src,f):
        seen={(src,f)};dq=deque(seen)
        while dq:
            x,g=dq.popleft()
            for i,(u,v,p,q) in enumerate(edges):
                if u==x and g[i]<p: n=(v,g[:i]+(g[i]+1,)+g[i+1:])
                elif v==x and g[i]>-q: n=(u,g[:i]+(g[i]-1,)+g[i+1:])
                else: n=None
                if n and n not in seen: seen.add(n);dq.append(n)
                if u==x and v==x: pass
                elif False: pass
        return seen
    st=(0,tuple([0]*len(edges)));seen={st};dq=deque([st]);res={}
    while dq:
        v,f=dq.popleft()
        ra=reach(a,f);rb=reach(b,f)
        fa=[g for x,g in ra if x==b];fb=[g for x,g in rb if x==a]
        res.setdefault(v,set()).add((bool(fa),bool(fb)))
        nx=[(v+1,g) for g in fa]+[(v-1,g) for g in fb]+[(v,g) for x,g in ra if x==a]+[(v,g) for x,g in rb if x==b]
        for s in nx:
            if s not in seen: seen.add(s);dq.append(s)
    return res
def cuts(edges,nv,a,b):
    F=G=10**9
    for m in range(1<<nv):
        if m>>a&1 and not m>>b&1:
            o=i=0
            for u,v,p,q in edges:
                x,y=m>>u&1,m>>v&1
                if x and not y:o+=p;i+=q
                if y and not x:o+=q;i+=p
            F=min(F,o);G=min(G,i)
    return F,G
random.seed(5);n=0;seenv=set()
for t in range(1500):
    nv=random.choice([2,3,4]);m=random.randint(1,5)
    E=[]
    for _ in range(m):
        u,v=random.sample(range(nv),2);E.append((u,v,random.randint(0,2),random.randint(0,2)))
    import math
    if math.prod(p+q+1 for *_,p,q in E)>400: continue
    r=explore(E,nv,0,1);F,G=cuts(E,nv,0,1)
    assert set(r)==set(range(-G,F+1)),(E,r,F,G)
    for v,s in r.items(): assert s=={(v<F,v>-G)},(E,v,s,F,G)
    n+=1;seenv.add((F,G))
print("ok",n,sorted(seenv))
