import sys
sys.argv=['x']
exec(open('handoff/open-questions/counterexamples/partial/sweep-travel/crescent.py').read().split("s=(0,0,0)")[0])
from collections import defaultdict
start=(0,0,0);goal=tuple(len(w)-1 for w in W)
def mk(xt,xe,yt,ye):
    def bits(edges,n):
        b=[0]
        for k in range(n-1): b.append(b[-1]^(k in edges))
        return b
    return (xt,bits(xe,len(W[xt])),yt,bits(ye,len(W[yt])))
def run(m,cp=None,need=True):
    # true reduced word kept explicitly as tuple, counts of shortest first-exit walks; prune by winding via stack length
    xt,xb,yt,yb=m
    f0=1 if cp is None else 0
    lay={(start,(),f0):1};d=0;seen={(start,(),f0)}
    while lay:
        ans=sum(c for (u,w,f),c in lay.items() if u==goal and f and (w==() or not need))
        if ans: return d,ans
        new=defaultdict(int)
        for (u,w,f),c in lay.items():
            if u==goal: continue
            for v in nb(u):
                ww=w
                for t,b,l in((xt,xb,1),(yt,yb,2)):
                    dd=b[v[t]]-b[u[t]]
                    if dd:
                        z=l*dd; ww=ww[:-1] if ww and ww[-1]==-z else ww+(z,)
                if not need: ww=()
                k=(v,ww,f or v==cp)
                if k not in seen: new[k]+=c
        seen|=set(new); lay=new; d+=1
        if d>200: return None
CP=(11,9,3)
for name,m,cp in [('main',mk(2,{6,9},0,{4,7,9,13}),CP),('r2',mk(0,{0,13},2,{3,18}),CP),('r3',mk(0,{9,15},2,{1,10}),CP),('r4',mk(0,{4,15},2,{1,10}),CP),('r5',mk(0,{0,2,5,11},2,{5,7,15,17}),(9,3,17))]:
    print(name,run(m),run(m,cp,False),run(m,cp),flush=True)
