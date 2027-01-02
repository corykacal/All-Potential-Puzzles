import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
YH,ZH=-26,102; PX=17.5; XS=[-1.5*PX,-.5*PX,.5*PX,1.5*PX]
def puck(r,w,c=2.0):
    m=Manifold.cylinder(w-2*c,r,r,48).translate([0,0,c])
    a=Manifold.cylinder(c,r-c,r,48); b=Manifold.cylinder(c,r,r-c,48).translate([0,0,w-c])
    return Manifold.batch_hull([a,m,b]).translate([0,0,-w/2]).rotate([0,90,0])
def seg(p,q,r0,r1,w,c=2.0):
    return Manifold.batch_hull([puck(r0,w,c).translate([0,*p]),puck(r1,w,c).translate([0,*q])])
def finger(w=14.5,s=1.0):
    P=[(0,0),(-25,5),(-35,-31),(-2,-57)]
    f=puck(10,w)
    g=join(seg(P[0],P[1],8.5,7.5,w),)
    k1=seg(P[1],P[2],7.6,6.6,w-1); k2=seg(P[2],(P[3][0],P[3][1]),6.6,5.2,w-2)
    tip=Manifold.cylinder(14,2.6,3.0,32).translate([0,4,-70]); tipj=seg(P[3],(4,-58),5,3.4,9,1.5)
    knuck=[puck(8.6,w).translate([0,*P[1]]),puck(7.8,w).translate([0,*P[2]])]
    return join(f,g,k1,k2,tip,tipj,*knuck)
F=finger()
def pose(ang,x): return F.rotate([-ang,0,0]).translate([x,YH,ZH])
def gem(r):
    a=Manifold.cylinder(r*.45,r,r*.62,8).translate([0,0,r*.12]); b=Manifold.cylinder(r*1.0,0.1,r,8).translate([0,0,-r*.88]); return Manifold.batch_hull([a,b])
def palm():
    out=Polygon([(-24,60),(-33,78),(-36,100),(-31,110),(31,110),(36,100),(33,78),(24,60),(17,38),(-17,38)]).buffer(3,16)
    slab=solid2(out,24).rotate([90,0,0]).translate([0,24,0])     # y from 0..24
    col=rod(16,40).translate([0,0,10])
    hubs=[]
    for x in (-2*PX-2.2,2*PX+2.2): hubs.append(Manifold.batch_hull([puck(10,4,1).translate([x,YH,ZH]),box(4,10,20).translate([x,8,ZH-12])]))
    ax=rod(4,4*PX+6).rotate([0,90,0]).translate([-2*PX-3,YH,ZH])
    top=Manifold.batch_hull([box(4*PX+6,14,10).translate([0,8,ZH-4])])
    shelf=Manifold.batch_hull([box(26,20,4).translate([0,-6,46]),box(20,4,4).translate([0,2,38])])
    return join(slab,col,ax,shelf,*hubs)
def cuff(studs,thumb=None):
    body=revolve2([(17,30),(48,30),(50,28),(50,25),(40,12),(17,12)])-rod(16.6,60)
    parts=[body]
    for r,a in studs:
        t=math.radians(a); parts.append(join(rod(3,6.5),rod(3,3,48,1.2).translate([0,0,6.5])).translate([r*math.sin(t),-r*math.cos(t),29.9]))
    return join(parts)
base=revolve2([(0,0),(46,0),(46,5),(36,11),(0,11)])
def thumb(az):
    p=[(40,24),(57,40),(62,62),(54,80)]
    q=[(-a,b) for a,b in p]
    t=join(seg(q[0],q[1],8,8.5,17),seg(q[1],q[2],8.5,7.5,16),seg(q[2],q[3],7.5,5.5,15),puck(9,17).translate([0,*q[1]]),puck(8.2,16).translate([0,*q[2]]))
    return t.rotate([0,0,az])
S=[(29,-35),(37,-20),(45,10),(29,20),(37,50),(45,-60),(37,80),(45,100),(37,-95),(45,35)]
def scene(levels,opn,c,g,th):
    s=[(base,"navy"),(palm(),"navy"),(cuff(S).rotate([0,0,c]),"yellow")]
    for x,a in zip(XS,levels): s.append((pose(a*6.5+opn,x),"silver"))
    s.append((thumb(th),"silver")); s.append((gem(15).rotate([12,0,20]).translate(g),"red")); return s
if __name__=="__main__":
    a=scene([0,0,0,0],0,0,(0,-32,66),12); b=scene([3,3,3,3],125,-70,(0,-50,150),-75)
    b2=scene([3,3,3,3],120,-70,(0,-40,140),75)
    film("tmp/d1.png",[a,b,b2],draft=True,tilt=18,yaw=-24)
