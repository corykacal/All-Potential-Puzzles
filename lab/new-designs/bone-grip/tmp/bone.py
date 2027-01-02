import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit"))); sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),".")))
from hand import *
import itertools
def bone(p,q,rs,r0,r1,n=12,flat=1.0):
    """bone between two 3D points: thick ends, slim waist"""
    p=np.array(p,float);q=np.array(q,float); pts=[]
    for k in range(n+1):
        t=k/n; e=(1-t)*r0+t*r1; s=abs(2*t-1)**2.2; pts.append((p+(q-p)*t, rs+(e-rs)*s))
    S=[Manifold.sphere(r,28).translate(list(c)) for c,r in pts]
    return join([Manifold.batch_hull([S[i],S[i+1]]) for i in range(n)])
def finger_b(w=14,last=False):
    P=[(0,0),(-27,4),(-37,-34),(-6,-58)]
    v=lambda p:(0,*p)
    hub=puck(10,PX-1.2,1.2)
    b1=bone(v(P[0]),v(P[1]),4.3,8.2,7.2); b2=bone(v(lerp(P[1],P[2],.0)),v(P[2]),3.9,7.4,6.4); b3=bone(v(P[2]),v(P[3]),3.6,6.4,4.6)
    claw=Manifold.batch_hull([Manifold.sphere(4.6,28).translate([0,*P[3]]),Manifold.cylinder(2,3.5,3.5,32).translate([0,4,-65])])
    pin=join(Manifold.cylinder(7,3.5,3.5,40).translate([0,4,-70]),Manifold.cylinder(1,2.7,3.5,40).translate([0,4,-71]))
    f=join(hub,b1,b2,b3,claw,pin)
    return f^Manifold.cube([w+ (PX-1.2-w),200,200],True)
FB=finger_b()
def poseb(ang,x): return FB.rotate([-ang,0,0]).translate([x,YH,ZH])
def palm_b():
    parts=[]
    wr=Manifold.batch_hull([rod(17,2).translate([0,0,34]),rod(17,2).translate([0,0,10])])
    parts.append(wr)
    wristtop=Manifold.batch_hull([Manifold.sphere(9,32).translate([x,4,44]) for x in (-15,15)]+[rod(16,2).translate([0,0,33])])
    parts.append(wristtop)
    for i,x in enumerate(XS):
        parts.append(bone((x*.45,6,46),(x*.98,0,ZH-4),5.0,8,9.5))
    parts.append(Manifold.batch_hull([puck(7,4*PX).translate([0,0,ZH-3])]))
    for x in (-2*PX-3,2*PX+3): parts.append(Manifold.batch_hull([puck(9.5,5,1).translate([x,YH,ZH]),puck(8,5,1).translate([x,2,ZH-4])]))
    parts.append(rod(4,4*PX+14).rotate([0,90,0]).translate([-2*PX-7,YH,ZH]))
    return join(parts)
def thumb_b(side=-1):
    A=np.array([side*14,-2,48]);B=np.array([side*38,-12,66]);C=np.array([side*50,-22,88]);D=np.array([side*50,-30,108])
    return join(bone(A,B,5,8.5,7.5),bone(B,C,4.3,7.6,6.6),bone(C,D,3.8,6.6,4.6))
def cuff_b(studs,h=8):
    body=revolve2([(17.6,30),(50,30),(52,28),(52,23),(46,13),(17.6,13)])-rod(17.5,60)
    parts=[body]
    for r,a in studs:
        t=math.radians(a); parts.append(Manifold.batch_hull([rod(3.5,6),rod(3.5,2.5,48,1.4).translate([0,0,6])]).translate([r*math.sin(t),-r*math.cos(t),29.9]))
    return join(parts)
base_b=revolve2([(0,0),(50,0),(50,5),(42,11.5),(0,11.5)])
S0=[(38.2,36.6),(42.8,76.4),(31.3,19.8),(28.6,319.3),(21.8,107.6),(29.3,158.6)]
def scene(lv,opn,c,g,fing=poseb,gr=17):
    s=[(base_b,"navy"),(palm_b(),"grey"),(cuff_b(S0).rotate([0,0,c]),"yellow")]
    for x,a in zip(XS,lv): s.append((fing(a*7+opn,x),"white"))
    s.append((thumb_b(),"grey")); s.append((gem(gr).rotate([14,0,20]).translate(g),"red")); return s
if __name__=="__main__":
    a=scene([0,0,0,0],0,0,(0,-34,76)); b=scene([4,4,4,4],130,-70,(0,-40,150))
    film("tmp/d3.png",[a,b],draft=True,tilt=18,yaw=-28,size=(700,600))
    film("tmp/d3b.png",[a,b],draft=True,tilt=22,yaw=30,size=(700,600))
