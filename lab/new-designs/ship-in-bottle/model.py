import numpy as np, ctypes, math, os
from shapely.geometry import Polygon
from shapely import affinity
_L=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),"bfs.so"))
def solve(wall,hit,sx,sa,gx,ga,want_dist=False):
    n,X,T=wall.shape; w=wall.astype('u1').copy(); h=hit.astype('u1').copy()
    st=ctypes.c_int(); path=(ctypes.c_int*400)(); I=lambda v:(ctypes.c_int*len(v))(*map(int,v))
    d=np.empty(X*T**n,'i4') if want_dist else None
    r=_L.bfs(n,X,T,w.ctypes.data_as(ctypes.c_void_p),h.ctypes.data_as(ctypes.c_void_p),int(sx),I(sa),int(gx[0]),int(gx[1]),I(ga),ctypes.byref(st),path,400,0,d.ctypes.data_as(ctypes.c_void_p) if want_dist else None)
    out=[]
    if r>=0:
        for k in range(r+1):
            c=path[r-k]; a=[]
            for _ in range(n): a.append(c%T); c//=T
            out.append((c,*a[::-1]))
    return dict(shortest=r,states=st.value,route=out,dist=d)
class Ship:
    """p: pivot places from the stern, L: lengths, w: half widths, plane: 0 or 1, S: hull length"""
    def __init__(s,p,L,w,plane,S): s.p,s.L,s.w,s.plane,s.S=p,L,w,plane,S
    def shape(s,i,grow=0):
        L,w=s.L[i],s.w[i]
        q=Polygon([(-3,-2.5),(5,-3),(9,-w),(L*.55,-w),(L-3,-w*.62),(L,-2),(L,2),(L-3,w*.62),(L*.55,w),(9,w),(5,3),(-3,2.5)])
        return q.buffer(grow) if grow else q
class Bottle:
    """cap(X): free height above the pivots at distance X from the mouth"""
    def __init__(b,neck,hn,H,end,shoulder=18,dimples=(),lip=None): b.neck,b.hn,b.H,b.end,b.sh,b.d=neck,hn,H,end,shoulder,dimples
    def cap(b,X):
        X=np.asarray(X,float); t=np.clip((X-b.neck)/b.sh,0,1); c=b.hn+(b.H-b.hn)*np.sin(t*math.pi/2)
        r=14; e=np.clip((X-(b.end-r))/r,0,1); c=c-r*(1-np.sqrt(1-e*e))
        for (m,half,low) in b.d:                      # a dimple: low point at m, half width, free height there
            u=np.abs(X-m)/half; z=np.where(u<1,(1+np.cos(math.pi*np.clip(u,0,1)))/2,0); c=c-(c-low)*z
        c=np.where(X<0,1e3,c); return np.where(X>b.end,-1e3,c)
def tables(ship,bottle,dx,da,x0,x1,clr=1.0,gap=.6):
    xs=np.arange(x0,x1+1e-6,dx); A=np.arange(0,180+1e-6,da); n=len(ship.p)
    wall=np.zeros((n,len(xs),len(A)),bool); hit=np.zeros((n,n,len(A),len(A)),bool); P=[]
    for i in range(n):
        q=ship.shape(i); e=q.exterior; m=int(e.length/1.5); pts=np.array([e.interpolate(k/m,normalized=True).coords[0] for k in range(m)])
        P.append([affinity.translate(affinity.rotate(q,a,origin=(0,0)),ship.p[i],0) for a in A])
        for k,a in enumerate(np.radians(A)):
            X=ship.p[i]+pts[:,0]*math.cos(a)-pts[:,1]*math.sin(a); Y=pts[:,0]*math.sin(a)+pts[:,1]*math.cos(a)
            wall[i,:,k]=(Y[None,:]+clr>bottle.cap(xs[:,None]+X[None,:])).any(1)
        # hull end against the far wall
        wall[i,xs+ship.S>bottle.end-1,:]=True
    for i in range(n):
        for j in range(i):
            if ship.plane[i]==ship.plane[j]:
                for a in range(len(A)):
                    for b in range(len(A)):
                        if P[i][a].distance(P[j][b])<gap: hit[i,j,a,b]=hit[j,i,b,a]=True
    return xs,A,wall,hit
def label(route,xs,A,names):
    out=[]
    for u,v in zip(route,route[1:]):
        for k in range(len(u)):
            if u[k]!=v[k]: out.append(("ship %g>%g"%(xs[u[0]],xs[v[0]])) if k==0 else "%s %g>%g"%(names[k-1],A[u[k]],A[v[k]]))
    return out
