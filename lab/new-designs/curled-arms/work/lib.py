from fast import *; from solo import solo, strokes; import sys,pickle
HEAD=(-98,0,26); D=66; ds=2.; d0=-54.
def table(x,y,q,masts,rocks=(),clr=.5,rm=3.):
    q=np.ascontiguousarray(q,F); st=np.ascontiguousarray(np.array([HEAD]+list(rocks),F)); ma=np.array(masts,F); A=np.zeros((D,T),"u1")
    Lf.ship_table(fl(x),fl(y),len(q),pp(q),D,fl(d0),fl(ds),fl(rm),fl(clr),len(ma),pp(ma),len(st),pp(st),pp(A)); return A
def track(A,minsize=2):
    """deepest room with the ship inside, and the turning heights of its least-travel way out"""
    g,lab=solo(A.astype(bool)); 
    if not g["n"]: return None
    b,far,up,dn=strokes(g); m=max(b.values())
    if m<3: return m,None
    import heapq
    res=[]; dd=g["d"]
    ex=[r for r in range(g["n"]) if dd[r]==D-1]; dist={r:0 for r in ex}; nxt={}; h=[(0,r) for r in ex]
    while h:
        c,r=heapq.heappop(h)
        if c>dist[r]: continue
        for p in up[r]+dn[r]:
            if c+1<dist.get(p,1e9): dist[p]=c+1; nxt[p]=r; heapq.heappush(h,(c+1,p))
    s=min((r for r,c in b.items() if c==m),key=lambda r:dd[r]); path=[s]
    while path[-1] in nxt: path.append(nxt[path[-1]])
    hh=[dd[r] for r in path]; turn=[hh[0]]+[hh[i] for i in range(1,len(hh)-1) if (hh[i]-hh[i-1])*(hh[i+1]-hh[i])<0]
    return m,[float(d0+ds*t) for t in turn]
def geo(a): return (a["x"],a["side"]*a["py"],discs(curl_pts(a["p"],a["R"],a["rin"],a["tr"],a["h"],a.get("bend",0)),3.5,2.2,2.6))
if __name__=="__main__":
    seed=int(sys.argv[1]); secs=float(sys.argv[2]); rng=np.random.default_rng(seed); out=[]; t0=time.time(); n=0
    while time.time()-t0<secs:
        n+=1; sp=rng.uniform(26,44); masts=(-sp,0,sp) if rng.random()<.8 else (-sp/2,sp/2)
        py=rng.uniform(18,44); a=dict(x=rng.uniform(-66,66),py=py,p=rng.uniform(py*.6,py+30),R=rng.uniform(12,24),tr=rng.uniform(.4,1.7),rin=rng.uniform(6.2,10),h=int(rng.choice([-1,1])),side=1,bend=rng.uniform(-.3,.3)); a["R"]=max(a["R"],a["rin"]+3)
        r=track(table(*geo(a),masts))
        if r and r[1]: out.append((r[0],r[1],a,masts))
    out.sort(key=lambda z:(-z[0],-(max([z[1][i]-z[1][i+1] for i in range(1,len(z[1])-1)],default=0)))); print(n,len(out)); 
    for o in out[:25]: print(o[0],o[1],{k:round(v,2) for k,v in o[2].items()},[round(m) for m in o[3]])
    pickle.dump(out,open(f"lib{seed}.pkl","wb"))
