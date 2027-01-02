import sys,time
from sat import CASES,neg
def patches(H,h,labels,colour,F):
    """All connected patches with at most F triangles and signed boundary H[.][colour]."""
    dem={}
    for (a,b),r in H.items():
        x=r[colour]; dem[a,b]=max(0,x); dem[b,a]=max(0,-x)
    need=set(); used=set(); tri=[]; out=[]
    def add(a,b,c):
        und=[]
        for p,q in ((b,c),(c,a)):
            if (p,q) in dem:
                if dem[p,q]==0: break
                dem[p,q]-=1; und.append((0,p,q))
            elif (p,q) in need: need.remove((p,q)); und.append((1,p,q))
            else:
                e=(min(p,q),max(p,q))
                if e in used: break
                used.add(e); need.add((q,p)); und.append((2,p,q))
        else: return und
        undo(und); return None
    def undo(und):
        for k,p,q in reversed(und):
            if k==0: dem[p,q]+=1
            elif k==1: need.add((p,q))
            else: used.remove((min(p,q),max(p,q))); need.remove((q,p))
    def options(p,q,top):
        for w in range(min(top+1,labels)):
            if w!=p and w!=q:
                u=add(p,q,w)
                if u is not None: undo(u); yield w
    def go(top,rest):
        left=F-len(tri)
        if not need:
            if rest==0: out.append((tuple(tri),frozenset(used)))
            return
        if rest+len(need)>3*left or len(need)>left*3: return
        best=None
        for p,q in sorted(need):
            o=list(options(p,q,top))
            if best is None or len(o)<len(best[1]): best=((p,q),o)
            if len(o)<2: break
        (p,q),o=best
        need.remove((p,q))
        for w in o:
            u=add(p,q,w)
            if u is None: continue
            tri.append((p,q,w)); go(max(top,w+1),sum(dem.values())); tri.pop(); undo(u)
        need.add((p,q))
    p,q=max((e for e in dem if dem[e]),key=lambda e:-dem[e]); dem[p,q]-=1
    for w in range(min(h+1,labels)):
        if w in(p,q): continue
        u=add(p,q,w)
        if u is None: continue
        tri.append((p,q,w)); go(max(h,w+1),sum(dem.values())); tri.pop(); undo(u)
    return out
if __name__=="__main__":
    F=int(sys.argv[1])
    from collections import Counter
    for n,H in CASES.items():
        for c in range(3):
            t=time.time(); o=patches(H,5,9,c,F); print(n,c,dict(Counter(len(x) for x,_ in o)),round(time.time()-t,1),flush=True)
