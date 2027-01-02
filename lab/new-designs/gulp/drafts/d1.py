import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
# mimic chest: interior 5x3x2 cells of 17
c=17; W,D,H=5*c,3*c,2*c; w=5
def rx(m,deg,py,pz): return m.translate([0,-py,-pz]).rotate([deg,0,0]).translate([0,py,pz])
base=solid2(rounded(W+2*w,D+2*w,4),H+4)-box(W,D,H+5).translate([0,0,4])
# teeth on the front rim
def tooth(r,h): return rod(r,h,4,.6)
yF=-(D/2+w/2)
# lid: half barrel
R=(D+2*w)/2
prof=Point(0,0).buffer(R,48).intersection(rect2(-R,0,R,R*.8))
lid=solid2(prof,W+2*w).translate([0,0,-(W/2+w)]).rotate([90,0,90]) # extrude along x
inn=solid2(Point(0,0).buffer(R-5,48).intersection(rect2(-R,-1,R,R*.8-5)),W).translate([0,0,-W/2]).rotate([90,0,90])
plate=box(W+2*w,D+2*w,3)
zt=H+4
fx=[-34,-17,17,34]
def fang(x,y,l,r=5): return rod(r,l,32,1.6).rotate([180,0,0]).translate([x,y,0])
lidm=lid.translate([0,0,0])
fr=[rod(4.5,9,4,.5).rotate([0,0,45]).rotate([180,0,0]).translate([x,yF,0]) for x in np.linspace(-40,40,6)]
fangs=[fang(-34,0,30,6),fang(17,-17,15),fang(34,0,15)]
eyes=[ball(8).translate([s*20,-R*.62,R*.72]) for s in(-1,1)]
pup=[ball(3.6).translate([s*20,-R*.62-5.6,R*.72+2]) for s in(-1,1)]
hy,hz=(D/2+w),0
def L(deg): 
    f=lambda m: rx(m,-deg,hy,hz).translate([0,0,zt+.3])
    return [(f(lidm),"navy"),(f(join(fr+fangs)),"white"),(f(join(eyes)),"yellow"),(f(join(pup)),"black")]
bt=join([rod(4.5,9,4,.5).rotate([0,0,45]).translate([x,yF,zt]) for x in np.linspace(-32,32,5)])
tongue=sweep_tube([(0,10,10),(0,-28,12),(0,-40,10),(0,-50,4)],6).scale([1.7,1,1])
ing=lambda l: Manifold.batch_hull([box(l,15,1),box(l-4,11,14)])
gob=revolve2([(0,0),(7,0),(7,2),(2.5,5),(2.5,12),(8,18),(8,32),(6,32),(5.5,20),(0,17)])
crown=(tube(15,12.5,14)-join([rod(9,40,4,9).rotate([0,0,45]).rotate([90,0,0]).translate([0,20,21]).rotate([0,0,a]) for a in range(0,180,36)]))
gem=revolve2([(0,0),(8,8),(8,11),(5,15),(0,15)],8)
tre=[(ing(50).translate([70,-35,0]),"yellow"),(ing(32).rotate([0,0,80]).translate([95,0,0]),"yellow"),(gob.translate([-75,-35,0]),"orange"),(crown.translate([-80,10,0]),"yellow"),(gem.translate([45,-58,0]),"red"),(gem.translate([-45,-62,0]),"teal")]
start=[(base,"navy"),(bt,"white"),(tongue,"red")]+L(105)+tre
win=[(base,"navy"),(bt,"white")]+L(0)
pair("d1.png",start,win,draft=True,tilt=28,yaw=-24)
