import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
def xz(shape,t,y): return solid2(shape,t).rotate([90,0,0]).translate([0,y+t,0])
def R(x,z,w,h,y,t,r=5): return xz(affinity.translate(rounded(w,h,r),x,z),t,y)
# daruma / roly-poly man: lies on his face, stands when the weights are low
def doll():
    b=ball(50,96).scale([1,.9,1]); b=b+ball(34,96).translate([0,0,56])
    b=b-R(0,0,64,64,-50,30,10)
    return b
def face(): return join([ball(5).translate([s*12,-30,64]) for s in(-1,1)]), R(0,48,14,5,-36,6,2)
def w(up):
    a=[(R(-20,8 if up else -18,18,26,-38,14),"yellow"),(R(0,-6 if up else -18,18,26,-38,14),"yellow"),(R(20,8 if up else -18,18,26,-38,14),"yellow"),(R(-10 if up else 10,24,40,14,-38,14),"blue")]
    return a
e,m=face()
A=[(doll(),"navy"),(e,"white"),(m,"red")]+w(1); B=[(doll(),"navy"),(e,"white"),(m,"red")]+w(0)
pair("daruma0.png",[(x.rotate([0,80,0]),c) for x,c in A],B,draft=True,tilt=18,yaw=-15)
# goose with a golden egg
def goose():
    b=ball(50,96).scale([1.25,.62,.9])
    b=b+sweep_tube([(-45,0,15),(-60,0,40),(-62,0,62),(-55,0,80)],13,32)+ball(18,48).translate([-58,0,88])+Manifold.batch_hull([ball(5).translate([60,0,20]),ball(14).translate([45,0,5]),ball(3).translate([82,0,38])])
    b=b-R(4,-2,76,58,-40,22,12)-rod(13,60).translate([15,-16,-60])
    for s in(-1,1): b=b+rod(4,26).translate([0,s*14,-66])+box(24,16,4).translate([-4,s*14,-68])
    return b
beak=Manifold.batch_hull([ball(6).translate([-74,0,86]),ball(2.5).translate([-92,0,82])])
egg=ball(11,64).scale([1,1,1.3])
def gw(k): return [(R(-14,14,40,15,-28,12),"blue"),(R(30-6*k,-4,15,40,-28,12),"teal"),(R(8-30*k,-22,40,15,-28,12),"blue")]
pair("goose0.png",[(goose(),"white"),(beak,"orange"),(egg.translate([15,-20,2]),"yellow")]+gw(0),[(goose(),"white"),(beak,"orange"),(egg.translate([15,-16,-54]),"yellow")]+gw(1),draft=True,tilt=18,yaw=-22)
