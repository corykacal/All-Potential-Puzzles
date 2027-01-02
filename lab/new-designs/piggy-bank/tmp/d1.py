import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
def rb(x,y,z,r,n=40):
    b=Manifold.sphere(r,n); return Manifold.batch_hull([b.translate([sx*(x/2-r),sy*(y/2-r),sz*(z/2-r)]) for sx in(-1,1) for sy in(-1,1) for sz in(-1,1)])
P=20
def xz(shape,t,y):  # shapely in (x,z) -> solid of thickness t, front face at y, going +y
    return solid2(shape,t).rotate([90,0,0]).translate([0,y+t,0])
def cell(i,k): return (-50+P*(i+.5), -40+P*(k+.5))
def bar(i,k,l,d): 
    x,z=cell(i,k); w,h=(l*P-1,P-1) if d=='x' else (P-1,l*P-1)
    s=rounded(w,h,6); return xz(affinity.translate(s,x+(l-1)*P/2*(d=='x'),z+(l-1)*P/2*(d=='z')),12,-28)
def coin(x,z,y=-28):
    c=xz(Point(0,0).buffer(9.4,48),8,0)-xz(Point(0,0).buffer(7.2,48),1.4,-.2); c=c+xz(star2(5.5),1.2,.3); return c.translate([x,y+2,z])
def pin(i,k,out): x,z=cell(i,k); return xz(Point(0,0).buffer(8.6,48),16,-32 if out else -18).translate([x,0,z])
def pig():
    b=rb(136,62,112,26)
    b=b-xz(rounded(101,81,8),14,-29)-xz(rounded(97,77,10),14,-40)
    b=b-box(24,10,40).translate([cell(3,0)[0],-22,38])
    for sx in(-1,1):
        for sy in(-1,1): b=b+rod(9,30,48,11).translate([sx*42,sy*17,-70])
    b=b+rod(19,20,64,16).rotate([0,-90,0]).translate([-62,0,2])
    for s in(-1,1): b=b-rod(3.4,20,32).rotate([0,-90,0]).translate([-76,s*6.5,3])
    for s in(-1,1): b=b+solid2(Polygon([(-11,0),(11,0),(2,24),(-3,24)]).buffer(2),6).rotate([90,0,0]).rotate([0,-20,s*28]).translate([-46,s*19,48])
    t=np.linspace(0,1,40); b=b+sweep_tube([(66+20*u,7*math.sin(u*11),10+8*math.cos(u*11)*min(1,2*u)+10*u) for u in t],3)
    return b
eyes=join([ball(4).translate([-60,s*17,26]) for s in(-1,1)])
body=pig()
S=[(bar(0,3,2,'x'),"blue"),(bar(2,2,3,'x'),"blue"),(bar(1,0,2,'z'),"teal"),(bar(4,0,2,'z'),"teal"),(pin(2,1,1),"red"),(pin(0,1,0),"red")]
c=coin(*cell(3,0))
start=[(body,"navy"),(eyes,"black"),(c,"yellow")]+S
W=[(bar(0,3,2,'x'),"blue"),(bar(0,2,3,'x'),"blue"),(bar(1,0,2,'z'),"teal"),(bar(4,2,2,'z'),"teal"),(pin(2,1,0),"red"),(pin(0,1,0),"red")]
T=lambda m:m.rotate([0,180,0]).translate([0,0,0])
win=[(T(m),c) for m,c in [(body,"navy"),(eyes,"black")]+W]
win+=[(coin(0,0).rotate([-90,0,0]).translate([10,-55,-78+16]),"yellow")]
pair("pig0.png",start,win,draft=True,tilt=22,yaw=-25)
