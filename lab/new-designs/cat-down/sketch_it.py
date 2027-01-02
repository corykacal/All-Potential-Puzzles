"""Draw Cat Down at true size. Plate lies flat with z up, then stands up for the pictures."""
from board import *
from lib import puffy
FLOOR,TOP,GAP=4.0,10.2,.4
A=BOARD["arcs"]; S0=BOARD["start"]
def channel(extra=()):
    """undercut slots: wide at the floor, closing at 45 degrees to the neck width"""
    z=[FLOOR,5.8]; n=6; rise=CAV-SLOT; out=[solid2(slots(A,CAV),1.82,FLOOR-.01)]
    for k in range(n): out.append(solid2(slots(A,CAV-rise*(k+.5)/n),rise/n+.02,5.8+rise*k/n))
    out.append(solid2(slots(A,SLOT),9,5.8+rise-.01)); return join(out)
def holes():
    h,f=NODES[S0[0]],NODES[S0[1]]
    return join([rod(HIND+.35,20).translate([*h,FLOOR]),rod(FRONT+.35,20).translate([*f,FLOOR])])
def trunk2():
    p=Polygon(spline([(-27,EDGE+30),(-26,EDGE-5),(-29,GROUND+12),(-43,GROUND),(-43,GROUND-9),(43,GROUND-9),(43,GROUND),(29,GROUND+12),(26,EDGE-5),(27,EDGE+30)]))
    return p.intersection(rect2(-60,GROUND-8,60,40))
def tree():
    c=crown(); leaf=puffy(c,TOP-FLOOR,1.8,FLOOR)-channel()-holes()
    wood=solid2(unary_union([c,trunk2()]),FLOOR)
    return [(leaf,LEAF),(wood,WOOD)]
LEAF="navy"; WOOD="#b27a48"
def foot(r):
    z0=-(TOP+GAP-FLOOR)+.35; cone=r-NECK
    return rod(r,1.3).translate([0,0,z0])+rod(r,cone,r2=NECK).translate([0,0,z0+1.28])+rod(NECK,-z0-1.28+.5).translate([0,0,z0+1.28])
def cat(T=8.5):
    s,hc=cat_outline(); b=puffy(s,T,2.2)+foot(HIND)+foot(FRONT).translate([L,0,0])
    eye=join([solid2(affinity.scale(Point(hc[0]+q*3.6,hc[1]+.8).buffer(1.75,16),.8,1.25),.9,T-.1) for q in(-1,1)])
    x,y=hc; nose=solid2(Polygon([(x-1.3,y-2.3),(x+1.3,y-2.3),(x,y-3.9)]).buffer(.35),.9,T-.1)
    st=join([solid2(path2([(q*K,26*K),((q-1)*K,19.5*K)],2.1),.7,T-.1) for q in(4,11,18)]+[solid2(path2([(x+q,y+6.3),(x+q*.9,y+4)],1.3),.7,T-.1) for q in(-2.6,0,2.6)])^solid2(s.buffer(-1.2),30)
    return [(b,"orange"),(eye,"black"),(nose,"pink"),(st,"brown")]
def put(parts,x,y,deg,z=TOP+GAP): return [(m.rotate([0,0,deg]).translate([x,y,z]),c) for m,c in parts]
LEAN=8
def stand(parts): return [(m.translate([0,-GROUND,0]).rotate([90-LEAN,0,0]),c) for m,c in parts]
def ground():
    g=solid2(rounded(204,58,20),12,-12).translate([0,-14,0]); g=puffy(rounded(204,58,20).buffer(0),12,3,-12).translate([0,-14,0])
    bowl=revolve2([(0,0),(9,0),(11.5,7.5),(9.8,7.5),(8.6,3),(0,3)]).scale([1.15,1,1]).translate([81,-21,0]); milk=rod(9.6,1).scale([1.15,1,1]).translate([81,-21,5])
    return [(g,"green")],[(bowl,"sky"),(milk,"white")]
def at(p): a,b=NODES[p[0]],NODES[p[1]]; return a[0],a[1],math.degrees(math.atan2(b[1]-a[1],b[0]-a[0]))
def scene(pose,stood=True):
    g,b=ground(); return stand(tree()+put(cat(),*pose))+g+b
def home():
    g,b=ground(); c=[(m.rotate([90,0,0]).translate([18,-22,4.2*K+.1]),c) for m,c in cat()]
    return stand(tree())+g+c+b
if __name__=="__main__":
    d="draft" in sys.argv
    pair("pair.png" if not d else "p.png",scene(at(S0)),home(),tilt=13,yaw=-17,draft=d,zoom=1.06,**({} if not d else dict(size=(600,507))))
