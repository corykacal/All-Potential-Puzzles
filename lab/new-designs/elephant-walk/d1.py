from parts import *
H=9
def el(x,y,c,**k):
    g=elephant2(**k); kk=k.get("k",1)
    b=solid2(g,H,0)
    ear=affinity.translate(affinity.scale(Point(0,0).buffer(1,40),4.0*kk,5.2*kk),3.6*kk,6.6*kk)
    e=solid2(ear,1.6,H)
    eye=rod(.95,1.0,24).translate([10.2*kk,9.3*kk,H-.1])
    t=lambda m:m.translate([x*P,y*P,0.4])
    return [(t(b),c),(t(e),c),(t(eye),"black")]
W,Hh=6,4
river=4
paths=[((0,0),(3,0)),((0,0),(0,3)),((1,0),(1,2)),((0,3),(5,3)),((2,1),(2,3)),((3,0),(3,2)),((1,1),(2,1)),((5,1),(5,3)),((3,2),(5,2))]
def tray():
    full=rounded(5*P+32,3*P+36,9); full=affinity.translate(full,2.5*P,1.5*P)
    riv=rect2((river-.5)*P-3,-40,(river+.5)*P+3,4*P)
    ch=unary_union([path2([(a*P,b*P),(c*P,d*P)],11,True) for (a,b),(c,d) in paths])
    land=solid2(full.difference(riv).difference(ch),9,-9); low=solid2(full,5,-14)
    wat=solid2(full.intersection(riv).difference(ch),5,-9)
    return [(land,"tan"),(low,"brown"),(wat,"sky")]
def tree(x,y):
    return [(rod(2,12,24).translate([x,y,0]),"brown"),(ball(7).scale([1,1,.55]).translate([x,y,13]),"green")]
T=tray()
start=T+el(3,0,"red",trunk="up")+el(0,1,"yellow")+el(2,3,"teal",tail=False,k=.82)
win=T+el(5,3,"red",trunk="up")+el(4,3,"yellow")+el(3,3,"teal",tail=False,k=.82)
pair("d1.png",start,win,draft=True,tilt=58,yaw=-8)
