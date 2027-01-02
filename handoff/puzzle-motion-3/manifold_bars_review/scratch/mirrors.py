# split the rim of a surface with boundary into box sections; one three-position bar for each section closes the surface
import sys
from itertools import combinations, product
sys.path.insert(0,'/home/user/swarm/manifold_bars_review/lab')
import manifold_bars_review as r
def sections(sizes, studs):
    N=len(sizes); P={p for p in product(*map(range,sizes)) if not any((p[i],p[j]) in b for (i,j),b in studs.items())}
    def sh(p,i,d): return p[:i]+(p[i]+d,)+p[i+1:]
    deg={}
    for p in P:
        for i in range(N):
            q=sh(p,i,1)
            if q in P: deg[frozenset((p,q))]=sum(sh(p,j,d) in P and sh(q,j,d) in P for j in range(N) if j!=i for d in (1,-1))
    rim={e for e,k in deg.items() if k==1}; rimv={v for e in rim for v in e}
    subs=[[c for k in range(1,n+1) for c in combinations(range(n),k)] for n in sizes]
    found={}
    for B in product(*subs):
        V=[p for p in product(*B) if p in P]
        if not V or any(p not in rimv for p in V): continue
        VS=set(V); E={frozenset((p,sh(p,i,1))) for p in V for i in range(N) if sh(p,i,1) in VS}
        if not E or not E<=rim or any(all(p not in e for e in E) for p in V): continue
        found.setdefault(frozenset(E),tuple(tuple(sorted({p[i] for p in V})) for i in range(N)))
    return P,rim,found
def cover(rim,found,kmax):
    F=list(found); byedge={}
    for k,f in enumerate(F):
        for e in f: byedge.setdefault(e,[]).append(k)
    best=None
    def go(left,chosen,limit):
        if not left: return list(chosen)
        if len(chosen)==limit: return None
        e=min(left,key=lambda e:len(byedge.get(e,[])))
        for k in byedge.get(e,[]):
            if F[k]<=left:
                x=go(left-F[k],chosen+[k],limit)
                if x: return x
        return None
    for limit in range(1,kmax+1):
        x=go(frozenset(rim),[],limit)
        if x: return [found[F[k]] for k in x]
    return None
def close(sizes,studs,boxes):
    N=len(sizes); tracks=[('bar',n) for n in sizes]+[('bar',3)]*len(boxes)
    bad={k:set(v) for k,v in studs.items() if v}
    for t,B in enumerate(boxes):
        for i in range(N):
            s={(a,1) for a in range(sizes[i]) if a not in B[i]}
            if s: bad[i,N+t]=s
    rules=[(i,j,lambda a,b,s=s:(a,b) not in s) for (i,j),s in bad.items()]
    P=r.legal_poses(tracks,rules); return tracks,bad,P,r.surface_report(tracks,P)
if __name__=='__main__':
    sizes=[3]*4; studs={(0,1):{(0,2)},(0,2):{(2,2)},(0,3):{(1,2)},(1,2):{(1,1)},(1,3):{(0,0)},(2,3):{(2,2),(0,0)}}
    P,rim,found=sections(sizes,studs); print(len(P),'poses, rim',len(rim),'sections',len(found))
    b=cover(rim,found,8); print('mirrors',b and len(b),b)
    if b and len(b)<=5:
        t,bad,Q,rep=close(sizes,studs,b); print(len(t),'bars',len(Q),'poses',sum(map(len,bad.values())),'studs (chi, orientable)',rep); print(bad)
