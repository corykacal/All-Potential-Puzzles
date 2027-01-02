from geo import *
import random
# planet: outer ball, round core hole, diamond cracks, ring drops on last
RP=46
def planet_parts():
    core=rod(14,70).translate([0,0,-35]); out=[]
    full=ball(RP,96)-rod(14.3,200).translate([0,0,-100])
    groups=[[(0,0),(1,0),(1,1)],[(0,1),(0,2),(1,2)],[(0,3),(1,3),(1,4),(0,4)],[(0,5),(1,5),(1,0+6)]]
    C=6; h=30; w=2*math.pi/C
    def cell(s,i):
        x=(2*i-s)*w/2; z=(s-.5)*h
        pts=[(x-w/2,z),(x,z-h),(x+w/2,z),(x,z+h)]; return pts
    def wedge(pts):
        P=Polygon([(a*26,z) for a,z in pts]).buffer(-.3)
        f=solid2(P,60,8); f=f.refine_to_length(4)
        return f.warp_batch(lambda v:np.c_[v[:,2]*np.cos(v[:,0]/26),v[:,2]*np.sin(v[:,0]/26),v[:,1]])
    shards=[full^wedge(cell(s,i)) for s in (0,1) for i in range(C)]
    low=full-join([wedge(cell(s,i)) for s in (0,1) for i in range(C)]); 
    return core,shards,low
core,shards,low=planet_parts()
ring=(tube(74,54,3,128)+tube(70,58,4,128)).translate([0,0,-1.5]).rotate([18,10,0])
parts=low.decompose(); parts.sort(key=lambda p:p.bounding_box()[2])
rnd=random.Random(2); lift=55
bot=[parts[0]]; top=parts[-1]
win=[(core,"orange")]+[(p,"blue") for p in parts]+[(s,"blue" if k%2 else "teal") for k,s in enumerate(shards)]+[(ring,"yellow")]
win=[(p.translate([0,0,RP]),c) for p,c in win]
start=[(core,"orange"),(parts[0],"blue")]+[(s,"blue" if k%2 else "teal") for k,s in enumerate(shards) if k in (0,1,5)]
start=[(p.translate([0,0,RP]),c) for p,c in start]
for k,s in enumerate(shards):
    if k in (0,1,5): continue
    a=k*0.9; s=s.rotate([0,70,0]); b=s.bounding_box(); start.append((s.translate([95*math.cos(a)-(b[0]+b[3])/2,70*math.sin(a)-(b[1]+b[4])/2,-b[2]]),"blue" if k%2 else "teal"))
start.append((ring.rotate([-18,-10,0]).translate([170,0,2]),"yellow"))
pair("t_planet.png",start,win,draft=True,tilt=25)
# skull with snake
def skull():
    cr=ball(40,96).scale([.95,1.15,1]).translate([0,4,62]); jaw=Manifold.batch_hull([box(44,30,8).translate([0,-18,6]),box(56,44,6).translate([0,-10,34])])
    s=cr+jaw
    for x in (-15,15): s=s-ball(11.5,48).scale([1,1.6,1.05]).translate([x,-40,54])
    s=s-Manifold.batch_hull([rod(5,30,32).rotate([90,0,0]).translate([0,-20,38]),rod(1.5,30,32).rotate([90,0,0]).translate([0,-20,48])])
    for k in range(-3,4): s=s-box(1.2,12,15).translate([k*6,-34,14])
    s=s-box(50,14,1.6).translate([0,-34,20])
    return s
sk=skull(); pts=[]
for k in range(120):
    t=k/119; a=-2.2+t*6.6; r=46-6*abs(t-.5); pts.append((r*math.cos(a),r*1.12*math.sin(a)+2,24+70*t))
sn=sweep_tube(pts,4.5)+ball(7).scale([1.3,1,.8]).translate(list(map(float,pts[-1])))
cut=[solid2(Polygon([(0,0),(200*math.cos(a),200*math.sin(a)),(200*math.cos(a+1.25),200*math.sin(a+1.25))]),200,66) for a in np.arange(0,6.2,1.2566)]
pieces=[sk^c for c in cut]; face=sk-solid2(disc2(200),100,66)
start=[(face,"white"),(sn.translate([-130,0,-20]),"green")]
for k,p in enumerate(pieces):
    p=p.rotate([180,0,0]); b=p.bounding_box(); start.append((p.translate([[80,120,90,-50,40][k]-(b[0]+b[3])/2,[-60,0,60,70,90][k]-(b[1]+b[4])/2,-b[2]]),"white"))
pair("t_skull.png",start,[(sk,"white"),(sn,"green")],draft=True,tilt=20,yaw=-20)
