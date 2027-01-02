import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
# --- cuckoo clock (standing, front = -y)
def up(m): return m.rotate([90,0,0])
def clock(h,m,pend,out):
    house=Polygon([(-45,20),(45,20),(45,95),(0,135),(-45,95)]).buffer(-3).buffer(3)
    body=up(solid2(house,40))
    roof=up(solid2(path2([(-58,86),(0,139),(58,86)],8),56)).translate([0,8,0])
    win=up(solid2(rounded(24,26,4),30)).translate([0,-20,112])
    body=body-win
    dial=up(tube(33,28,4)).translate([0,-40,62]); face=up(rod(28,2)).translate([0,-40,62])
    marks=join([up(solid2(rounded(3,7 if k%3==0 else 4,1),3)).translate([0,0,24]).rotate([0,k*30,0]).translate([0,-41,62]) for k in range(12)])
    wh=up(solid2(unary_union([disc2(13)]+[affinity.rotate(rect2(-2,11,2,16),k*30,origin=(0,0)) for k in (0,1,3,4,6,7,9,11)]),3)).rotate([0,h*30,0]).translate([0,-43,62])
    hh=up(solid2(unary_union([path2([(0,0),(0,13)],5),Polygon([(-5,12),(5,12),(0,21)])]),3)).rotate([0,h*30,0]).translate([0,-46,62])
    mh=up(solid2(unary_union([disc2(6),path2([(0,0),(0,22)],4),Polygon([(-4,20),(4,20),(0,29)])]),3)).rotate([0,m*30,0]).translate([0,-49,62])
    pen=up(join(solid2(path2([(0,0),(0,-40)],4),3),rod(9,3).translate([0,-44,0]))).rotate([0,pend,0]).translate([0,-20,22])
    door=up(solid2(rounded(23,25,4),3)).translate([0,-40,112]) if not out else up(solid2(rounded(23,25,4),3)).rotate([0,0,-100]).translate([-14,-52,112])
    base=box(80,46,6).translate([0,-20,-30])+box(10,8,55).translate([-34,-8,-30])+box(10,8,55).translate([34,-8,-30])
    s=[(body,"brown"),(roof,"navy"),(dial,"white"),(face,"navy"),(marks,"white"),(wh,"grey"),(hh,"red"),(mh,"yellow"),(pen,"yellow"),(door,"green"),(base,"navy")]
    if out:
        b=join(ball(9).translate([0,-58,112]),ball(6.5).translate([0,-65,121]),Manifold.cylinder(8,2.4,0.3,24).rotate([90,0,0]).translate([0,-70,121]),box(5,26,4).translate([0,-42,106]))
        s.append((b,"sky"))
    return s
pair("tmp/d2_clock.png",clock(4.3,7,18,False),clock(0,0,0,True),draft=True,tilt=12,yaw=-20)
# --- turtle: shell turns, limbs come out
def turtle(out,turn):
    sh=revolve2([(0,8),(44,8),(46,12),(40,24),(26,34),(0,38)])
    gro=join([tube(r+1,r-1,40) for r in (20,)]+[box(2,60,40).translate([0,48,0]).rotate([0,0,k*60]) for k in range(6)])
    sh=sh-gro.translate([0,0,16]) if False else sh-join([box(2,40,20).translate([0,34,20]).rotate([0,0,k*60]) for k in range(6)])-(tube(15,13,40).translate([0,0,30]))
    belly=rod(42,7)
    limb=solid2(unary_union([path2([(0,0),(0,20)],15)]),9,4)
    L=[]
    for a,s in ((45,1),(135,1),(225,1),(315,1)): L.append(limb.translate([0,(28 if out else 12)+12*out,-1]).rotate([0,0,a]))
    head=join(solid2(path2([(0,0),(0,20)],14),10,6),Manifold.sphere(11,48).scale([1,1.2,.9]).translate([0,26,13])).translate([0,26 if out else 6,0])
    eyes=join(ball(2.2).translate([8,57,18]),ball(2.2).translate([-8,57,18])) 
    tail=Manifold.cylinder(18,5,1,24).rotate([90,0,0]).translate([0,-38 if out else -22,9])
    s=[(belly,"navy"),(sh.rotate([0,0,turn]),"teal")]+[(l,"lime") for l in L]+[(head,"lime"),(tail,"lime")]
    if out: s.append((eyes,"black"))
    return s
pair("tmp/d2_turtle.png",turtle(0,20),turtle(1,0),draft=True,tilt=40,yaw=150)
# --- pocket knife
def knife(angL,angR):
    cap=path2([(0,0),(100,0)],26); s=[]
    n=4; t=5; g=.6
    for k in (0,n): pass
    side=solid2(cap,4)
    s+=[(side.translate([0,0,-4.4]),"red"),(side.translate([0,0,n*t+.4]),"red")]
    for k in range(n):
        bl=Polygon([(-9,-8),(0,-10),(70-8*k,-8),(78-8*k,-2),(60-8*k,6),(0,8),(-9,6)]).buffer(1)
        s.append((solid2(affinity.rotate(bl,angL[k],origin=(0,0)),t-g,k*t),"silver"))
        br=Polygon([(-9,-8),(0,-9),(30+8*k,-6),(34+8*k,0),(20,7),(-9,7)]).buffer(1); br=affinity.scale(br,-1,1,origin=(0,0))
        s.append((solid2(affinity.translate(affinity.rotate(br,-angR[k],origin=(0,0)),100,0),t-g,k*t),["blue","yellow","green","orange"][k]))
    return [(m.rotate([90,0,0]).translate([-50,0,13]),c) for m,c in s]
pair("tmp/d2_knife.png",knife([160,110,60,30],[150,100,50,120]),knife([0]*4,[0]*4),draft=True,tilt=25,yaw=-25)
