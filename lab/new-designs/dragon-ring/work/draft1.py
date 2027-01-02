import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
import numpy as np, math
def center(kap,L=52,n=14):
    # kap: list of curvatures (deg per whole length/len) piecewise
    a=0;p=np.zeros(2);P=[p.copy()];ds=L/n
    for i in range(n):
        k=kap[min(len(kap)-1,int(i*len(kap)/n))]
        a+=math.radians(k)/n*len(kap)
        p=p+ds*np.array([math.cos(a),math.sin(a)]);P.append(p.copy())
    return np.array(P)
def foot(P,r0=7,r1=3):
    n=len(P); rs=np.linspace(r0,r1,n)
    from shapely.ops import unary_union
    return unary_union([unary_union([Point(*P[i]).buffer(rs[i],24),Point(*P[i+1]).buffer(rs[i+1],24)]).convex_hull for i in range(n-1)]),rs
def bevel(shape,h,z=0,c=2):
    s=[solid2(shape,h-c,z)]
    for k in range(1,5):
        t=k/4; s.append(solid2(shape.buffer(-c*(1-math.cos(t*math.pi/2))),c*math.sin(t*math.pi/2),z+h-c))
    return join(s)
def arm(kap,L=52):
    P=center(kap,L); f,rs=foot(P); body=bevel(f.union(Point(0,0).buffer(9,32)),9)
    suck=join([rod(rs[i]*.42,1.2,24).translate([P[i][0],P[i][1],8.7]) for i in range(2,len(P),1)])
    return body,suck
def ship():
    hull=Polygon([(28*math.cos(t)*(1),11*math.sin(t)*(1-.25*math.cos(t))) for t in np.linspace(0,2*math.pi,60,endpoint=False)])
    h=join([solid2(hull.buffer(-4+k),2.1,k*2) for k in range(5)])
    mast=rod(3,44).translate([0,0,8])
    sail=box(4,34,22).translate([0,0,27])^rod(60,60,96).rotate([90,0,0]).translate([-55,30,38])
    sail=box(3,36,24).translate([2,0,24])
    flag=solid2(Polygon([(0,0),(14,4),(0,8)]),2).rotate([90,0,0]).translate([0,1,43])
    return [(h,"brown"),(mast,"tan"),(sail,"white"),(flag,"red")]
R=46; n=5
sea=solid2(disc2(60),12)-solid2(rect2(-30,-13,30,13).buffer(0),9,4)
shapes=[[40,40,160],[-20,60,200],[30,80,120],[60,0,220],[0,90,170]]
cols=["red","orange","pink","purple","teal"]
def scene(ths,shipat=None):
    S=[(sea,"navy")]
    for i in range(n):
        b,s=arm(shapes[i]); a=90+72*i; T=[R*math.cos(math.radians(a)),R*math.sin(math.radians(a)),12.5]
        S+= [(b.rotate([0,0,ths[i]]).translate(T),cols[i]),(s.rotate([0,0,ths[i]]).translate(T),"white")]
        S+= [(rod(4,11).translate([T[0],T[1],12]),"navy")]
    for m,c in ship():
        S.append((m.translate([0,0,4]) if not shipat else m.rotate([0,0,-20]).translate(shipat),c))
    return S
inn=[90+72*i+180-20 for i in range(n)]
out=[90+72*i-30 for i in range(n)]
if __name__=="__main__":
    pair("kraken0.png",scene(inn),scene(out,[95,-60,0]),draft=True,tilt=50)
