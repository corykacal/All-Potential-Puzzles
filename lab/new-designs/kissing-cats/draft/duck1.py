import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
def ear(side):
    # bill half pointing +x : x 20..75, y 1..17, z -5..5
    o=Polygon([(18,1),(74,3),(80,8),(78,14),(66,18),(40,15),(18,20)]).buffer(3).buffer(-2.5)
    m=solid2(o,9,-4.5)^ball(82,96)
    d=rod(13,7,64).rotate([-90,0,0]).translate([0,20,0]); arm=Manifold.batch_hull([box(10,6,9).translate([20,20,-4.5]),box(10,7,18).translate([2,23.5,-9])])
    m=m+d+arm
    return m if side>0 else m.mirror([0,1,0])
def scene(a,b,t,f):
    head=ball(25,96); P=[]
    P.append((head,"white"))
    for s,g in((1,a),(-1,b)):
        e=ear(s).rotate([0,-g,0]); P.append((e,"orange"))
        P.append((ball(4.6).scale([1,.6,1]).translate([0,s*27,0]),"black"))
    top=(rod(11,6).translate([0,0,22])+box(8,7,16).translate([9,0,23])+box(8,7,10).translate([-9,0,23])).rotate([0,0,t]); P.append((top,"navy"))
    fr=(rod(11,6).translate([0,0,22])+box(8,7,12).translate([9,0,23])).rotate([0,0,f]).rotate([0,90,0]); P.append((fr,"navy"))
    body=revolve2([(0,-66),(30,-66),(32,-60),(26,-40),(14,-24),(0,-22)]); P.append((body,"white"))
    return P
pair("duck1.png",scene(0,0,0,0),scene(90,90,90,90),draft=True,tilt=14,yaw=35)
