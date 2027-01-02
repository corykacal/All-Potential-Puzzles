import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
up=lambda m:m.rotate([90,0,0])
def sc(parts): return [(up(m),c) for m,c in parts]
def clock(hour, out, wl, wr, pen):
    P=[]
    body=Polygon([(-62,-62),(62,-62),(62,40),(0,105),(-62,40)]).buffer(-3).buffer(3)
    P.append((solid2(body,8),"brown"))
    roof=path2([(-78,30),(0,112),(78,30)],13)
    P.append((solid2(roof,26),"black"))
    # dial
    R=50; saw=[]
    for k in range(12):
        a=math.radians(30*k); b=math.radians(30*k+30)
        saw+=[(R*math.sin(a),R*math.cos(a)),((R+5)*math.sin(b),(R+5)*math.cos(b))]
    dial=solid2(Polygon(saw),6,9); ang=-30*hour
    marks=[]
    import random; rnd=random.Random(3)
    for k in range(12):
        r0,r1=(37,47) if k%3 else (24,47)
        if k in(2,5,7): r0,r1=24,36
        marks.append(solid2(affinity.rotate(rect2(-2,r0,2,r1),-30*k-15,origin=(0,0)),4,15))
    hand=solid2([disc2(9),Polygon([(-4,0),(4,0),(3,30),(9,30),(0,46),(-9,30),(-3,30)])],4,19)
    P.append((dial.rotate([0,0,ang]),"white")); P.append((join(marks).rotate([0,0,ang]),"navy")); P.append((hand.rotate([0,0,ang]),"yellow"))
    # weights
    for x,w,c in((-26,wl,"red"),(26,wr,"blue")):
        y=-95+w*14
        cone=revolve2([(0,-22),(7,-18),(11,-6),(10,6),(5,14),(0,16)]).rotate([-90,0,0]).translate([x,y,24])
        rodm=solid2(rounded(7,70,3).buffer(0),4,20).translate([x,y+45,0])
        P.append((join(cone,rodm),c))
    a=pen*24
    pend=join(solid2(path2([(0,0),(0,-50)],5),4,14),solid2(affinity.translate(disc2(15),0,-52),6,13)).rotate([0,0,a]).translate([0,-56,0])
    P.append((pend,"green"))
    # door and bird
    hole=rod(13,40).translate([0,66,-5])
    P=[(m-hole if i<2 else m,c) for i,(m,c) in enumerate(P)]
    zb=30 if out else 0
    bird=join(ball(9).translate([0,64,zb+4]),ball(7).translate([0,73,zb+9]),rod(4,30).translate([0,64,zb-30]))
    beak=rod(3,8,24,.3).translate([0,72,zb+15])
    P.append((bird,"yellow")); P.append((beak,"orange"))
    for s in(-1,1): P.append((ball(1.6).translate([s*4,76,zb+14]),"black"))
    door=solid2([affinity.translate(disc2(15),0,66)],4,9)-rod(5,40).translate([0,71,0])
    P.append((door.translate([0,-26 if out else 0,0]),"teal"))
    return sc(P)
pair("cuckoo.png",clock(3,False,1,0,-1),clock(12,True,0,1,1),draft=True,tilt=12,yaw=-25)
