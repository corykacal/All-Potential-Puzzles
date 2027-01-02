import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
# draft B: mouse, three cats that pivot, cheese
def cat(x,y,a):
    body=path2([(-26,0),(18,0)],17); tail=LineString([(-26,0),(-40,3),(-52,-3),(-62,2)]).buffer(3.5)
    head=Point(28,0).buffer(13); ears=unary_union([Polygon([(20,7),(26,20),(33,10)]),Polygon([(20,-7),(26,-20),(33,-10)])])
    m=join(solid2(unary_union([body,tail,head,ears]).buffer(1),9,7),ball(11).scale([1,1,.6]).translate([28,0,14]),ball(9).scale([2.6,.95,.6]).translate([-4,0,14]))
    eyes=join([rod(2.4,3).translate([34,t*5,18]) for t in(1,-1)]); piv=rod(3,20).translate([0,0,3])
    f=lambda s:s.rotate([0,0,a]).translate([x,y,0])
    return [(f(m),"black"),(f(eyes),"yellow"),(f(piv),"grey")]
def cheese(x,y): return [((solid2(Polygon([(-12,-9),(14,0),(-12,9)]),11,4)-ball(4).translate([-4,-7,13])-ball(3).translate([2,2,15])).translate([x,y,0]),"yellow")]
def mouse(x,y,a=0):
    b=ball(8).scale([1.35,1,1]).translate([0,0,10]); e=join([rod(4,2).rotate([0,70,0]).translate([4,t*5,15]) for t in(1,-1)]); t=sweep_tube([(-9,0,8),(-16,3,7),(-24,-2,6)],1.3)
    return [(join(b,e,t).rotate([0,0,a]).translate([x,y,0]),"red")]
def house():
    b=solid2(rounded(200,170,8),4); w=solid2(rounded(200,170,8),22)-solid2(rounded(192,162,5),30,-1)
    ws=join([box(50,4,18).translate([-72,20,3]),box(4,50,18).translate([20,-57,3]),box(50,4,18).translate([72,-10,3]),box(4,40,18).translate([-20,62,3])])
    return [(b,"tan"),(join(w,ws),"navy")]
S=house()+cat(-45,-20,80)+cat(35,35,10)+cat(50,-40,140)+mouse(-85,-70,30)+cheese(80,65)
W=house()+cat(-45,-20,130)+cat(35,35,-40)+cat(50,-40,95)+mouse(62,62,0)+cheese(80,65)
pair("d2.png",S,W,draft=True,tilt=58,yaw=-15)
# draft C: owl with turnstile eyes, looks at you at the end
def eye(x,y,a):
    d=solid2(Point(0,0).buffer(27),6,14)-solid2(path2([(0,0),(30,0)],17.5),20,10)
    iris=tube(13,9,1.5).translate([0,0,20]); 
    p=rod(8,7.5).translate([12,0,14])
    f=lambda s:s.rotate([0,0,a]).translate([x,y,0])
    return [(f(solid2(Point(0,0).buffer(27),7,13)-p),"yellow"),(f(rod(9,8).translate([12,0,13])),"black")]
def owl(a1,a2,bp):
    o=unary_union([affinity.scale(Point(0,0).buffer(1,64),62,80),Polygon([(-58,35),(-56,92),(-15,74),(15,74),(56,92),(58,35)])]).buffer(-5).buffer(5)
    b=solid2(o,13); wings=join([solid2(affinity.rotate(affinity.scale(Point(s*52,-20).buffer(1,48),16,50),s*12),6,13) for s in(1,-1)])
    beak=solid2(Polygon([(-9,22),(9,22),(0,2)]).buffer(1),10,13)
    lane=solid2(LineString([(0,-5),(0,-60),(30,-60),(30,-20),(-28,-20),(-28,-50)]).buffer(6),5,10)
    return [(b-lane,"navy"),(wings-lane,"teal"),(beak,"orange")]+eye(-29,38,a1)+eye(29,38,a2)+[(ball(8).translate([*bp,14]),"red")]
pair("d3.png",owl(200,80,(-28,-50)),owl(-60,-120,(0,-8)),draft=True,tilt=62,yaw=-12)
