from model import *
from shapely.ops import unary_union
def coarse(ship,bottle,dx,x0,x1,clr=1.0,gap=.6):
    """five places per mast: forward, swinging, up, swinging, back. A swinging mast takes up its whole swept area."""
    xs=np.arange(x0,x1+1e-6,dx); n=len(ship.p); wall=np.zeros((n,len(xs),5),bool); hit=np.zeros((n,n,5,5),bool); P=[]
    for i in range(n):
        q=ship.shape(i); ro=lambda a: affinity.rotate(q,a,origin=(0,0)); L=ship.L[i]
        s1=unary_union([ro(a) for a in range(0,91,9)]).buffer(.4); s2=affinity.scale(s1,-1,1,origin=(0,0))
        row=[ro(0),s1,ro(90),s2,ro(180)]; P.append([affinity.translate(r,ship.p[i],0) for r in row])
        for k,r in enumerate(row):
            e=r.exterior; m=int(e.length/2); pts=np.array([e.interpolate(u/m,normalized=True).coords[0] for u in range(m)])
            wall[i,:,k]=(pts[None,:,1]+clr>bottle.cap(xs[:,None]+ship.p[i]+pts[None,:,0])).any(1)
        wall[i,xs+ship.S>bottle.end-1,:]=True
    for i in range(n):
        for j in range(i):
            if ship.plane[i]==ship.plane[j]:
                for a in range(5):
                    for b in range(5):
                        if P[i][a].distance(P[j][b])<gap: hit[i,j,a,b]=hit[j,i,b,a]=True
    return xs,wall,hit
NM=["forward","(swing)","up","(swing)","back"]
def clabel(route,xs,names="abcde"):
    out=[]
    for u,v in zip(route,route[1:]):
        for k in range(len(u)):
            if u[k]!=v[k]: out.append(("ship %g>%g"%(xs[u[0]],xs[v[0]])) if k==0 else "%s %s>%s"%(names[k-1],NM[u[k]],NM[v[k]]))
    return out
