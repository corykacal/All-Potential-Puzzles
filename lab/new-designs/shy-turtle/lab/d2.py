import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
# flower with a bee: petals on turning pivots, all pushed out by one ring
def flower(r,ang):
    sc=[(rod(52,5)-rod(44,4).translate([0,0,3]),"navy"),(rod(40,3.6),"grey")]
    for k in range(5):
        pet=Manifold.batch_hull([ball(9).scale([1,1,.6]),ball(15).scale([1,1,.45]).translate([20,0,2]),ball(5).scale([1,1,.5]).translate([40,0,7])])
        pet=pet-ball(13).scale([1.3,.7,.5]).translate([20,0,11])
        sc.append((pet.rotate([0,0,ang]).translate([r,0,9]).rotate([0,0,72*k]),"pink"))
    bee=ball(8).scale([1.4,1,1]).translate([0,0,13]); 
    sc.append((bee,"yellow")); sc.append((join([tube(8.3*s,1,2.0).rotate([0,90,0]).translate([x,0,13]) for x,s in((-4,.93),(1,1))]),"black"))
    sc.append((join([ball(6).scale([.8,1.5,.2]).rotate([0,0,0]).translate([0,s*7,22]) for s in(1,-1)]),"white"))
    return sc
pair("d2.png",flower(24,128),flower(40,0),draft=True,tilt=55,yaw=15)
# dragon eye behind scales
def eye(r,a):
    sc=[(rod(66,8)-rod(58,8).translate([0,0,4]),"navy"),(ball(30).scale([1,1,.5]).translate([0,0,5]),"yellow"),(ball(30.4).scale([1,1,.5]).translate([0,0,5])^box(8,44,40),"black")]
    for k in range(6):
        s=solid2(Polygon([(-30,-12),(-6,-20),(22,0),(-6,20),(-30,12)]).buffer(3),6,18,top=.8)
        sc.append((s.rotate([0,0,a]).translate([-r,0,0]).rotate([0,0,60*k]),"teal"))
    return sc
pair("d3.png",eye(24,0),eye(62,0),draft=True,tilt=65,yaw=15)
