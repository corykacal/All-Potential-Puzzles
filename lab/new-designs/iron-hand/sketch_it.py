"""Draws the iron hand at true size (mm). x runs along the axle, the front is -y, z is up. python3 sketch_it.py [draft]"""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
Z0=116; W=18; GAP=5; RB=13; STEP=30; LANES="RLRL"; TH=3.2   # axle height, finger width, the one gap, barrel, angle step, comb, tooth depth
C=(8,-26); RH=10                                            # hilt centre (forward, up from the axle) and radius
X0=-(4*W+GAP)/2
def side(shape,w):                                          # a (forward, up) outline made into a slab of width w along x, centred
    return solid2(shape,w).rotate([90,0,0]).rotate([0,0,-90]).translate([w/2,0,0])   # u->-y, v->z
def turn(m,a): return m.rotate([-a,0,0])                    # opens a finger by a degrees about the axle
def arc(c,r,a0,a1,k=24): t=np.radians(np.linspace(a0,a1,k)); return list(zip(c[0]+r*np.cos(t),c[1]+r*np.sin(t)))
TIP=(1,-50)
def finger(k=0):
    ln=(0,2,1,-3)[k]                                         # little differences in length, as on a real hand
    line=[(4,-3),(15,-5),(21,-13),(22.6,-25),(21,-40-ln),(14,-52-ln)]
    f=side(path2(line,10.5),W-3.4)
    for p0,p1 in(((20.5,-10),(22.6,-21)),((22.6,-26),(21.2,-38-ln)),((20.3,-42.5-ln),(15.5,-50.5-ln))): f+=side(path2([(p0[0]+2.9,p0[1]-.6),(p1[0]+2.9,p1[1]-.6)],8),W-5.5)   # armour plates
    b=side(disc2(RB),W-.6)
    spur=side(Polygon([(-2.2,9),(2.2,9),(1.5,RB+6),(-1.5,RB+6)]).buffer(.3),4)
    f=f+b+turn(spur,-25+50)                                  # the knuckle spike: behind the top when folded
    dog=Polygon([(8,-1.4),(RB-.3,-1.7),(RB-.3,1.7),(8,1.4)])
    for k in range(4): f+=side(rotp(dog,90*k),TH).translate([W/2-.3+TH/2-.05,0,0])
    slot=Polygon([(6.6,-1.9),(RB+1,-2.2),(RB+1,2.2),(6.6,1.9)])
    for k in range(12): f-=side(rotp(slot,30*k),TH+.5).translate([-W/2+TH/2,0,0])
    return f-side(disc2(5.4),W*3)
def rotp(s,a): return affinity.rotate(s,a,origin=(0,0))
def lane(i,g): return X0+W*(i+.5)+(0 if i<g else GAP)
COMB=45                                                     # a spike meets the comb when its finger has turned this far
def comb(lanes=LANES):
    bar=solid2(rounded(4*W+GAP+8,15,2),5.0).translate([0,0,-2.5])           # a flat strip, seen in the spike's frame: its long side along x
    bar=bar.translate([0,0,0])
    s=bar
    for i,l in enumerate(lanes):
        x=X0+W*(i+.5)+(0 if l=="L" else GAP); s-=box(5,9,12).translate([x,-5.4,-6])
    return s
def comb_at(lanes=LANES): return turn(comb(lanes).rotate([90,0,0]).translate([0,0,RB+8]),25+COMB).translate([0,0,Z0])
def hand():
    O=lambda m:m.translate([0,0,Z0])
    w=4*W+GAP
    palm=side(Polygon([(-20,-4),(-20,-82),(17,-82),(18,-64),(12,-61),(2,-59),(-6,-52),(-7.5,-24),(-14,-14),(-15.5,-4)]).buffer(1.2).buffer(-1.2),w+18)
    cheek=Polygon([(-20,2),(-20,-60),(15,-64),(23,-46),(23,-27),(18.8,-25.5)]+arc(C,RH+.7,0,-180,20)+[(-3.5,-12),(9,-8)]).union(disc2(11.5))
    arm=side(cheek.buffer(-1).buffer(1),8)
    b=O(palm+arm.translate([w/2+5.2,0,0])+arm.translate([-w/2-5.2,0,0]))
    b-=O(side(disc2(RB+7.2),w+.8))
    # cuff: a flared armour sleeve that stands on the table
    cuff=Manifold.batch_hull([solid2(rounded(w+18,40,14),1).translate([0,1,Z0-80]),solid2(rounded(84,44,18),1).translate([0,1,22])])
    flare=Manifold.batch_hull([solid2(rounded(84,44,18),1).translate([0,1,26]),solid2(rounded(112,78,30),4).translate([0,1,0])])
    rim=solid2(rounded(118,84,32),5).translate([0,1,0]); band=solid2(rounded(93,53,20),5).translate([0,1,24])
    return b,cuff+flare,rim+band
def thumb():
    pts=[(-42,2,Z0-76),(-62,-3,Z0-70),(-79,-7,Z0-56),(-90,-10,Z0-28)]
    return sweep_tube(pts,9,24)
def sword(at=None):
    L=4*W+GAP+24
    grip=side(disc2(RH),L)
    for k in range(-4,5): grip+=side(disc2(RH+.0),3).translate([k*10.5,0,0])
    guard=Manifold.batch_hull([side(Point(0,d).buffer(6),7).translate([L/2+3,0,0]) for d in(-26,26)])+ball(8).translate([L/2+3,0,26])+ball(8).translate([L/2+3,0,-26])
    pom=ball(13.5).translate([-L/2-7,0,0])
    bl=Manifold.batch_hull([side(Polygon([(-3,0),(0,14),(3,0),(0,-14)]),1).translate([L/2+6,0,0]),side(Polygon([(-2.6,0),(0,11.5),(2.6,0),(0,-11.5)]),1).translate([L/2+88,0,0]),ball(1).translate([L/2+112,0,0])])
    return grip,guard+pom,bl
def scene(a,g,held=True,pose=None,lanes=LANES,colors=("yellow",)*4):
    b,c,r=hand(); s=[(b,"navy"),(c,"navy"),(r,"grey"),(thumb(),"navy")]
    for i in range(4): s.append((turn(finger(i),a[i]*STEP).translate([lane(i,g),0,Z0]),colors[i]))
    s.append((comb_at(lanes),"silver"))
    gr,gp,bl=sword()
    for m,col in((gr,"brown"),(gp,"orange"),(bl,"silver")):
        m=m.translate([0,-C[0],Z0+C[1]])
        if not held: m=m.translate([0,C[0],-Z0-C[1]]).rotate([82,0,0]).rotate([0,0,-6]).translate([6,-74,RH+3.8]) if pose is None else pose(m)
        s.append((m,col))
    return s
if __name__=="__main__":
    d="draft" in sys.argv
    pair("pair.png",scene((0,0,0,0),2),scene((5,5,5,5),2,False),draft=d,tilt=33,yaw=-22)
    film("draft/back.png",[scene((0,0,0,0),2),scene((1,0,2,5),1),scene((5,0,0,5),1),scene((5,5,0,0),1)],draft=True,tilt=35,yaw=150)
