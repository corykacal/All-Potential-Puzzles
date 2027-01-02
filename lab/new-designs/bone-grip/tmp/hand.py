import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
YH,ZH=-24,104; PX=18; XS=[(i-1.5)*PX for i in range(4)]
W=15.0
def puck(r,w,c=1.6):
    return Manifold.batch_hull([Manifold.cylinder(w,r-c,r-c,40),Manifold.cylinder(w-2*c,r,r,40).translate([0,0,c])]).translate([0,0,-w/2]).rotate([0,90,0])
def seg(p,q,r0,r1,w,c=1.6): return Manifold.batch_hull([puck(r0,w,c).translate([0,*p]),puck(r1,w,c).translate([0,*q])])
def lerp(a,b,t): return (a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t)
# finger outline in (y,z) measured from the axle, closed position
J=[(0,0),(-25,2),(-36,-34),(-4,-60)]
def finger():
    hub=puck(10.5,W+1.5,1.2)
    s0=seg(lerp(J[0],J[1],.15),J[1],8.2,7.2,W)
    k1=puck(8.6,W+.6).translate([0,*J[1]])
    s1=seg(lerp(J[1],J[2],.1),J[2],7.4,6.4,W-1.5)
    k2=puck(7.6,W-.6).translate([0,*J[2]])
    s2=seg(lerp(J[2],J[3],.1),J[3],6.4,5.0,W-3)
    claw=Manifold.batch_hull([puck(5,W-4).translate([0,*J[3]]),Manifold.cylinder(1,3.5,3.5,32).translate([0,4,-64])])
    pin=Manifold.cylinder(8,3.5,3.5,40).translate([0,4,-71])
    return join(hub,s0,k1,s1,k2,s2,claw,pin)
F=finger()
def pose(ang,x): return F.rotate([-ang,0,0]).translate([x,YH,ZH])
def gem(r,n=8):
    t=Manifold.cylinder(r*.38,r,r*.62,n).translate([0,0,r*.12]); m=Manifold.cylinder(r*.12,r,r,n)
    b=Manifold.cylinder(r*.85,.3,r,n).translate([0,0,-r*.85]); return Manifold.batch_hull([t,m,b])
