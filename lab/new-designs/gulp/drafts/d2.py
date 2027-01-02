import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
# whale, flat, seen from above; fish swim into a rib cage
t=np.linspace(0,1,80)
body=unary_union([affinity.scale(disc2(1),72,42),affinity.translate(affinity.scale(disc2(1),40,30),35,6)])
tail=LineString([(50,8),(85,22),(102,44)]).buffer(11)
fl=unary_union([affinity.rotate(affinity.scale(disc2(1),20,8),a,origin=(0,0)) for a in(0,)])
fluke=unary_union([affinity.translate(affinity.rotate(affinity.scale(disc2(1),21,8),60),92,62),affinity.translate(affinity.rotate(affinity.scale(disc2(1),21,8),0),120,48)])
W=unary_union([body,tail,fluke]).buffer(6).buffer(-6)
room=rect2(-38,-22,42,24).buffer(4)
mouth=Polygon([(-38,-10),(-90,-30),(-90,8),(-38,8)])
jaw=Polygon([(-36,-14),(-36,-26),(-52,-36),(-78,-24),(-76,-16),(-50,-20)]).buffer(3)
plate=solid2(W,3); wall=solid2(W.difference(room).difference(mouth),13,3)
ribs=join([solid2(path2([(x,-28),(x+5,0),(x,30)],4),3,14) for x in np.arange(-26,40,17)])
def fish(l,h):
    b=affinity.scale(disc2(1),l*.40,h*.46); b=affinity.translate(b,-l*.08,0)
    tl=Polygon([(l*.2,0),(l*.48,h*.38),(l*.42,0),(l*.48,-h*.38)]).buffer(1)
    return solid2(unary_union([b,tl]),9,3.2)-rod(1.6,4).translate([-l*.3,h*.12,10])
F=[(33,20,"orange"),(33,20,"yellow"),(50,15,"teal"),(33,15,"red"),(33,30,"green")]
S=[(-120,-10),(-130,25),(-125,-40),(-160,0),(-165,35)]
E_=[(-20,13),(-20,-10),(20,-14),(28,16),(14,3)]
eye=ball(3.5).translate([-50,16,16])
def sc(pos,jr,ribc="white"):
    r=[(plate,"navy"),(wall,"navy"),(ribs,"white"),(eye,"white")]
    j=solid2(affinity.rotate(jaw,jr,origin=(-36,-20)),13,3)
    r.append((j,"navy")); 
    for (l,h,c),(x,y) in zip(F,pos): r.append((fish(l,h).translate([x,y,0]),c))
    return r
pair("d2.png",sc(S,28),sc(E_,-14),draft=True,tilt=60,yaw=-8)
# pocket knife
han=unary_union([rounded(110,26,13)])
back=solid2(han,3); 
def blade(kind):
    if kind==0: s=Polygon([(0,-5),(70,-5),(88,2),(70,7),(0,6)])
    if kind==1: s=unary_union([rect2(0,-5,62,4)]+[Polygon([(x,-5),(x+6,-5),(x+3,-9)]) for x in range(6,60,6)])
    if kind==2: s=unary_union([rect2(0,-5,30,5),Point(34,2).buffer(10)]).difference(Point(36,-4).buffer(5))
    if kind==3: s=path2([(0,0)]+[(x,4*math.sin(x*.5)) for x in np.arange(12,52,1)],4)
    if kind==4: s=unary_union([rect2(0,-4,44,4),rect2(40,-5,50,5)])
    return unary_union([s.buffer(.8),Point(0,0).buffer(7)])
cols=["silver","teal","orange","yellow","purple"]
def knife(ang,cover):
    o=[(back,"grey")]
    for i,a in enumerate(ang):
        px=-44 if i%2==0 else 44
        b=solid2(blade(i),4,3.3+ (i//2)*4.4)
        if i%2: b=b.mirror([1,0,0])
        o.append((b.rotate([0,0,a]).translate([px,0,0]),cols[i]))
    o.append((solid2(han,3,17).rotate([0,0,0]),"red") if cover else (solid2(han,3,17).translate([44,0,0]).rotate([0,0,-70]).translate([-44,-0,0]),"red"))
    return o
pair("d3.png",knife([95,-60,140,-110,40],0),knife([0]*5,1),draft=True,tilt=62,yaw=-15)
