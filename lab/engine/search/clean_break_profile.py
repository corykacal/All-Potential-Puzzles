# Clean Break. Joints right along the shortest solution, for chosen widths. Run: python clean_break_profile.py
import random, collections, sys, time
def profile(sz, trials=150):
    N=sum(sz); k=len(sz); H=N//2
    def canon(s):
        i=[x[0] for x in s].index(0)
        if s[i][1]==0: t=s[i:]+s[:i]
        else:
            r=tuple((a,1-f) for a,f in reversed(s)); j=[x[0] for x in r].index(0); t=r[j:]+r[:j]
        return tuple(t)
    def cuts(s):
        pos=[0]
        for a,f in s: pos.append(pos[-1]+sz[a])
        o=[]
        for i in range(k):
            if pos[i]>=H: break
            for j in range(i+1,k):
                if pos[j]-pos[i]==H: o.append((i,j))
        return o
    def flip(s,c):
        i,j=c; return canon(s[:i]+tuple((a,1-f) for a,f in reversed(s[i:j]))+s[j:])
    home=canon(tuple((a,0) for a in range(k)))
    d={home:0}; ways={home:1}; q=collections.deque([home]); deg=collections.Counter()
    while q:
        u=q.popleft(); cs=cuts(u); nx=set(flip(u,c) for c in cs); deg[len(cs)]+=1
        for v in nx:
            if v not in d: d[v]=d[u]+1; ways[v]=0; q.append(v)
            if d[v]==d[u]+1: ways[v]+=ways[u]
    far=max(d,key=d.get); layers=collections.Counter(d.values())
    # one solution, describe
    u=far; path=[u]
    while u!=home:
        for c in cuts(u):
            v=flip(u,c)
            if d[v]==d[u]-1: u=v; path.append(u); break
    def adj(s): # correct neighbour joints
        n=0
        for i in range(k):
            (a,f),(b,g)=s[i],s[(i+1)%k]
            if f==g and ((f==0 and b==(a+1)%k) or (f==1 and b==(a-1)%k)): n+=1
        return n
    good=[adj(p) for p in path]; best=good[0]; loss=0
    for g in good: best=max(best,g); loss=max(loss,best-g)
    rng=random.Random(1); T=[]; t0=time.time()
    for t in range(trials):
        u=far; n=0; last=None
        while u!=home and n<200000:
            o=[flip(u,c) for c in cuts(u)]; o2=[x for x in o if x!=last] or o; last=u; u=rng.choice(o2); n+=1
        T.append(n)
        if time.time()-t0>8: break
    T.sort()
    print('widths',' '.join(str(30*12//N*s) for s in sz),'deg | positions',len(d),'| deepest',d[far],'flips, shortest solutions',ways[far],'| straight cuts per position',dict(sorted(deg.items())),'| right joints along solution',good,'biggest setback',loss,'| random play median',T[len(T)//2])
for s in [(1,1,1,1,2,3,3),(2,2,2,2,2,2),(1,1,1,2,2,2,3),(1,1,1,1,1,3,1,3),(1,1,1,2,1,1,1,4),(1,1,2,1,2,1,1,3),(1,1,1,1,2,1,1,4),(1,1,1,2,1,1,2,3),(1,1,1,1,1,2,2,3)]: profile(s)
