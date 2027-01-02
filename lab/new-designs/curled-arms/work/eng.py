import ctypes as C, numpy as np, math, heapq, sys, time
L=C.CDLL(__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"libeng.so")))
F=np.float32
def curl_pts(p,R,rin,turns,h,bend=0.0):
    """Centre line of an arm in its own frame, post at the origin. Spiral round (p,0)."""
    n=max(24,int(40*turns)); s=np.linspace(0,1,n); a=math.pi/2-2*math.pi*turns*s; rho=R+(rin-R)*s
    sp=np.c_[p+rho*np.cos(a),rho*np.sin(a)]
    t=np.linspace(0,1,9)[:-1]           # stalk: cubic from origin to the top of the spiral, tangent +x there
    P0,P3=np.array([0,0.]),sp[0]; P1=np.array([p*.15,R*(.55+bend)]); P2=P3-np.array([p*.45,0])
    st=((1-t)**3)[:,None]*P0+(3*(1-t)**2*t)[:,None]*P1+(3*(1-t)*t*t)[:,None]*P2+(t**3)[:,None]*P3
    q=np.r_[st,sp]; q[:,1]*=h; return q
def discs(q,r0,r1,step=2.2):
    L_=np.r_[0,np.cumsum(np.hypot(*np.diff(q,axis=0).T))]; n=int(L_[-1]/step)+2; u=np.linspace(0,L_[-1],n)
    return np.c_[np.interp(u,L_,q[:,0]),np.interp(u,L_,q[:,1]),r0+(r1-r0)*u/L_[-1]]
def run(arms,masts,static,T=72,D=60,d0=-60,ds=2.5,rm=3.,clr=.5,full=False,maxr=20000):
    """arms: list of (x,y,discs)."""
    nd=np.array([len(a[2]) for a in arms],"i4"); disc=np.concatenate([a[2] for a in arms]).astype(F).ravel(); piv=np.array([[a[0],a[1]] for a in arms],F).ravel()
    st=[(a[0],a[1],5.5,i) for i,a in enumerate(arms)]+[(x,y,r,-1) for x,y,r in static]; st=np.array(st,F).ravel()
    ma=np.array(masts,F); rd,rs,rc=(np.zeros(maxr,"i4") for _ in range(3)); ea,eb=np.zeros(200000,"i4"),np.zeros(200000,"i4"); ne=C.c_int()
    out=np.zeros(D*T**3,"i4") if full else None
    pp=lambda a:a.ctypes.data_as(C.c_void_p) if a is not None else None
    n=L.rooms(T,D,C.c_float(d0),C.c_float(ds),C.c_float(rm),C.c_float(clr),pp(nd),pp(disc),pp(piv),len(masts),pp(ma),len(st)//4,pp(st),maxr,pp(rd),pp(rs),pp(rc),200000,pp(ea),pp(eb),C.byref(ne),pp(out))
    if n<0: return None
    return dict(n=n,d=rd[:n],size=rs[:n],cell=rc[:n],e=np.c_[ea,eb][:ne.value],out=out,T=T,D=D)
def strokes(g):
    """Least number of ship strokes (runs in one direction, arms turning freely) from every room to an exit room at the last station."""
    up=[[] for _ in range(g["n"])]; dn=[[] for _ in range(g["n"])]
    for a,b in g["e"]: up[a].append(b); dn[b].append(a)
    INF=10**9; far={}; h=[]
    for r in np.flatnonzero(g["d"]==g["D"]-1): far[(r,1)]=1; h.append((1,r,1))
    # backwards: state (room, direction used to leave it)
    heapq.heapify(h)
    while h:
        c,r,s=heapq.heappop(h)
        if far[(r,s)]<c: continue
        # predecessor p reached r by moving s' : p --s'--> r then leaves with s
        for s2,pre in((1,dn[r]),(-1,up[r])):
            k=c+(s2!=s)
            for p in pre:
                if far.get((p,s2),INF)>k: far[(p,s2)]=k; heapq.heappush(h,(k,p,s2))
    best={}
    for (r,s),c in far.items(): best[r]=min(best.get(r,INF),c)
    return best,far,up,dn
