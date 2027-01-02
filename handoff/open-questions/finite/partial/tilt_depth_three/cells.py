"""Independent cell-by-cell check of a certificate."""
import itertools
def build(n,arcs,cert,P=12):
    a,s,rk,R=cert
    # assign real coordinates: ranks plus private in-plane heights
    ex=[[] for _ in range(3)]
    for e,r in R.items():
        if r[0]=='F':
            U,d=r[1],r[3]; i,j=e; side=s[j]   # side=+1: last run increases U, so h below j
            yi,yj=rk[U][i],rk[U][j]
            if side==1: h=(yi+.5 if yi<yj else None) if d==1 else min(yi,yj)-.5
            else: h=(yi-.5 if yi>yj else None) if d==-1 else max(yi,yj)+.5
            assert h is not None
            ex[U].append((h,e))
    maps=[];H={}
    for w in range(3):
        keys=sorted([(r,()) for r in set(rk[w])]+[(h,e) for h,e in ex[w]])
        mp={k:P*(t+1) for t,k in enumerate(keys)}; maps.append(mp)
        for h,e in ex[w]: H[e]=mp[h,e]
    pads=[tuple(maps[w][rk[w][v],()] for w in range(3)) for v in range(n)]
    cells=set(pads)
    def run(p,q,cap):
        w=[t for t in range(3) if p[t]!=q[t]]; assert len(w)==1,(p,q); w=w[0]
        d=1 if q[w]>p[w] else -1; x=list(p)
        if cap: y=list(p); y[w]-=d; cells.add(tuple(y))
        while True:
            cells.add(tuple(x))
            if tuple(x)==q: break
            x[w]+=d
    for e in arcs:
        i,j=e; r=R[e]; p=pads[i]; q=pads[j]; x=list(p); st=[p]
        if r[0]=='G': seq=[(r[1],q[r[1]]),(r[2],q[r[2]]),(r[3],q[r[3]])]
        else: seq=[(r[1],H[e]),(r[2],q[r[2]]),(r[1],q[r[1]])]
        for w,val in seq: x[w]=val; st.append(tuple(x))
        assert st[-1]==q
        for t in range(3): run(st[t],st[t+1],t>0)
    return cells,pads
def corners(n,arcs,cert,P=12):
    """pads and the four corner points and axes of every route"""
    cells,pads=None,None
    a,s,rk,R=cert; H={}; maps=[]
    for w in range(3):
        keys=[(r,()) for r in set(rk[w])]
        for e,r in R.items():
            if r[0]=='F' and r[1]==w:
                i,j=e; u,v=rk[w][i],rk[w][j]
                keys.append(((u+.5 if r[3]==1 else min(u,v)-.5) if s[j]==1 else (u-.5 if r[3]==-1 else max(u,v)+.5),e))
        mp={k:P*(t+1) for t,k in enumerate(sorted(keys))}; maps.append(mp)
        for k in keys:
            if k[1]: H[k[1]]=mp[k]
    pads=[tuple(maps[w][rk[w][v],()] for w in range(3)) for v in range(n)]; rt={}
    for e in arcs:
        r=R[e]; q=pads[e[1]]; x=list(pads[e[0]]); pt=[tuple(x)]
        seq=[(r[1],q[r[1]]),(r[2],q[r[2]]),(r[3],q[r[3]])] if r[0]=='G' else [(r[1],H[e]),(r[2],q[r[2]]),(r[1],q[r[1]])]
        for w,val in seq: x[w]=val; pt.append(tuple(x))
        rt[e]=(pt,[w for w,_ in seq])
    return pads,rt
def violation(n,arcs,cert):
    """None if the route table conditions hold, else the arcs involved in one failure.
    1. Two runs on one line that share a point are launches from one pad in opposite directions or arrivals at one pad in one direction.
    2. A run that contains a pad starts or ends there. No run contains a bend in the direction that its route does not use there."""
    pads,rt=corners(n,arcs,cert); L={}
    key=lambda c,w:(w,)+tuple(c[t] for t in range(3) if t!=w)
    for e,(pt,ax) in rt.items():
        for t in range(3):
            w=ax[t]; p,q=pt[t][w],pt[t+1][w]; L.setdefault(key(pt[t],w),[]).append((min(p,q),max(p,q),t,e,q>p))
    for v in L.values():
        for x,y in itertools.combinations(v,2):
            if max(x[0],y[0])>min(x[1],y[1]): continue
            if x[2]==y[2]==0 and x[3][0]==y[3][0] and x[4]!=y[4]: continue
            if x[2]==y[2]==2 and x[3][1]==y[3][1] and x[4]==y[4]: continue
            return x[3],y[3]
    for i in range(n):
        for w in range(3):
            for x in L.get(key(pads[i],w),[]):
                if x[0]<=pads[i][w]<=x[1] and not (x[2]==0 and x[3][0]==i or x[2]==2 and x[3][1]==i): return x[3],(i,i)
    for e,(pt,ax) in rt.items():
        for t in (1,2):
            w=3-ax[t-1]-ax[t]
            for x in L.get(key(pt[t],w),[]):
                if x[0]<=pt[t][w]<=x[1]: return e,x[3]
    return None
def table(n,arcs,cert): return violation(n,arcs,cert) is None
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def returns(cells,pads,i):
    """first returns: {j:(length, number of shortest words)}"""
    ix={p:k for k,p in enumerate(pads)}
    lev={pads[i]:1}; seen={pads[i]}; out={}; dep=0
    while lev:
        dep+=1; nx={}
        for p,c in lev.items():
            for d in D:
                q=p
                while True:
                    t=(q[0]+d[0],q[1]+d[1],q[2]+d[2])
                    if t not in cells: break
                    q=t
                if q in ix and q!=pads[i]:
                    k=ix[q]
                    if k not in out or out[k][0]==dep: out[k]=(dep,out.get(k,(0,0))[1]+c)
                elif q not in seen: nx[q]=nx.get(q,0)+c
        seen|=set(nx); lev=nx
    return out
def good(n,arcs,cert):
    cells,pads=build(n,arcs,cert)
    return all(returns(cells,pads,i)=={j:(3,1) for a,j in arcs if a==i} for i in range(n)),len(cells)
if __name__=="__main__":
    import random,time
    from t1f import solve
    from t1 import randreg
    K4=[(i,j) for i in range(4) for j in range(4) if i!=j]
    g5a=[(i,(i+d)%5) for i in range(5) for d in (1,2,3)]; perm=[1,2,0,4,3]
    g5b=[(i,j) for i in range(5) for j in range(5) if i!=j and perm[i]!=j]
    bad7=[(0, 1), (0, 4), (0, 6), (1, 0), (1, 4), (1, 5), (2, 3), (2, 5), (2, 6), (3, 0), (3, 1), (3, 4), (4, 0), (4, 1), (4, 2), (5, 2), (5, 3), (5, 6), (6, 2), (6, 3), (6, 5)]
    for nm,n,a in (('K4',4,K4),('5a',5,g5a),('5b',5,g5b),('bad7',7,bad7)):
        for m in (1,2,3,None):
            r=solve(n,a,maxfree=m)
            print(nm,m,None if r is None else good(n,a,r),flush=True)
            if r: break
    rng=random.Random(1)
    for n in (4,5,6,7,8,10):
        t=time.time(); k=0
        for _ in range(15):
            a=randreg(n,3,rng); r=solve(n,a)
            if r is None: print('none',n,a); continue
            k+=good(n,a,r)[0]
        print(n,k,round(time.time()-t,1),flush=True)
