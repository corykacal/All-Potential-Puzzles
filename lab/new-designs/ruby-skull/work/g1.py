import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
from shapely.geometry import Polygon, LineString, Point, MultiLineString
a=48.6; R=58.0; AL=12.0; ZF=3.0; ZC=ZF+8; ZT=18.2; ZB=19.6
N=dict(TL=(-a,a),tl=(-19,a),tr=(19,a),TR=(a,a),BL=(-a,-a),bl=(-19,-a),br=(19,-a),BR=(a,-a),L=(-a,0),R=(a,0),EL=(-19,80),ER=(19,80),oTL=(-76,a),oL=(-76,0),oTR=(76,a),oR=(76,0))
E=[('TL','tl'),('tl','tr'),('tr','TR'),('TR','R'),('R','BR'),('BR','br'),('br','bl'),('bl','BL'),('BL','L'),('L','TL'),('tl','EL'),('tr','ER'),('TL','oTL'),('oTL','oL'),('oL','L'),('TR','oTR'),('oTR','oR'),('oR','R')]
def lanes(edges=E): return unary_union([LineString([N[u],N[v]]) for u,v in edges])
def arc(c,r=R,d=AL,k=16): return LineString([(r*math.cos(math.radians(c-d+2*d*i/k)),r*math.sin(math.radians(c-d+2*d*i/k))) for i in range(k+1)])
def sl(w): return unary_union([arc(c).buffer(w) for c in (45,135,225,315)])
def lane_cut(line):
    parts=[solid2(line.buffer(8.8,16),10.9,ZF)]
    n=7
    for i in range(n):
        parts.append(solid2(line.buffer(8.8-3.55*(i+.5)/n,16,join_style=2 if i>2 else 1),3.55/n+.01,ZF+10.9+3.55*i/n))
    parts.append(solid2(line.buffer(5.25,16,join_style=2),20,ZF+14.4))
    return join(parts)
def skull2():
    cr=affinity.scale(Point(0,86).buffer(1,64),50,42)
    ch=Polygon([(-43,70),(-36,58),(-25,52),(25,52),(36,58),(43,70)])
    jaw=Polygon([(-25,60),(-22,34),(-15,28),(15,28),(22,34),(25,60)])
    return unary_union([cr,ch,jaw]).buffer(-4).buffer(8).buffer(-4)
def board2():
    return unary_union([affinity.translate(Point(0,46).buffer(90,64),0,0),rect2(-90,-64,90,46)]).buffer(-10).buffer(10)
def bone(ang,lower,Z=ZB):
    sh=[]
    for s in (1,-1):
        sh.append(rect2(0,-5,R,5) if s==1 else rect2(-R,-5,0,5))
    body=unary_union(sh+[Point(s*(R+4),t*6).buffer(7.5,24) for s in (1,-1) for t in (1,-1)]+[Point(s*(R-3),0).buffer(7,24) for s in (1,-1)]).buffer(-2.5).buffer(5).buffer(-2.5)
    h=9.0
    m=join([solid2(body.buffer(-d),h-z0,Z) for d,z0 in ((0,2.4),(.5,1.5),(1.2,.8),(2.2,.25),(3.2,0))])
    hub=rod(13.5,h+2).translate([0,0,Z-1]); m=m-hub
    dz=0 if lower else 4.6
    hubp=rod(12.9,4.4).translate([0,0,Z+dz])
    arms=solid2(rect2(-15,-5,15,5),4.4,Z+dz)
    m=join(m,hubp,arms)-rod(5.0,60).translate([0,0,0])
    pegs=[rod(3.5,Z+1-(ZF+2)).translate([s*R,0,ZF+2]) for s in (1,-1)]
    return join([m]+pegs).rotate([0,0,ang])
def ang(b,s):   # bone A: 45 deg, B:135. s in 0,1
    if b==0: return 45+(AL if s==0 else -AL)
    return 135-(AL if s==0 else -AL)
def teeth():
    return [rect2(x-.6,34,x+.6,62) for x in (-12,-4,4,12)]
def scene(pos,st,edges=E):
    ln=lanes(edges); cut=lane_cut(ln)
    slots=solid2(sl(4.0),40,ZF+1)
    eyes=[N['EL'],N['ER']]
    sk=skull2(); bd=board2()
    eyeh=join([rod(7.3,40).translate([x,y,ZF]) for x,y in eyes])
    base=solid2(bd,ZF)-join([rod(4,9,48).translate([x,y,ZF-1.6]) for x,y in eyes])
    plate=solid2(bd,ZT-ZF,ZF)
    sock=[Point(x,y).buffer(1) for x,y in eyes]
    skreg=solid2(sk,60,ZF)
    zs=ZT+1.0
    # skull relief: jaw low, cranium domed
    dome=join([solid2(affinity.scale(Point(0,88).buffer(1,64),46-k*1.5,38-k*1.5)^Polygon([(-60,66),(60,66),(60,140),(-60,140)]) if False else affinity.scale(Point(0,90).buffer(1,64),47-d,37-d).intersection(rect2(-60,66,60,140)).buffer(-1).buffer(1),h,ZT) for d,h in ((0,2.5),(.6,3.3),(1.5,4.1),(3,4.9),(5,5.4))])
    skull=join(solid2(sk,zs-ZF,ZF),dome)
    cone=join([revolve2([(7.3,ZF+13),(7.3,ZF+14.6),(14.5,ZT+5.6),(14.5,ZT+9),(0,ZT+9),(0,ZF+13)]).translate([x,y,0]) for x,y in eyes])
    liner=join([(revolve2([(7.3,ZF+13.2),(7.3,ZF+14.6),(14.4,ZT+5.5),(15.6,ZT+5.5),(15.6,ZF+14.4),(9,ZF+13.2)])).translate([x,y,0]) for x,y in eyes])
    linerhole=join([rod(15.6,40).translate([x,y,ZF+14.4]) for x,y in eyes])
    nose=solid2(unary_union([Polygon([(0,71),(-5.5,60),(5.5,60)]).buffer(1.5)]),10,ZT-1.5)
    tg=solid2(teeth(),10,ZT-.2)
    cutall=join(cut,slots,eyeh)
    plate=plate-skreg-cutall
    skull=skull-cutall-linerhole-nose-tg
    liner=liner-cut
    fl=[(base,"grey"),(join([rod(13,.4,48).translate([x,y,ZF-.05])-rod(4,2).translate([x,y,ZF-1]) for x,y in eyes]),"black")]
    post=rod(4.6,ZB+9.4-ZF).translate([0,0,ZF]); cap=revolve2([(0,ZB+9.2),(8,ZB+9.2),(8,ZB+10.4),(6,ZB+12),(0,ZB+12)])
    out=fl+[(plate,"navy"),(skull,"white"),(liner,"black"),(join(post,cap),"navy")]
    out+=[(bone(ang(0,st[0]),True),"yellow"),(bone(ang(1,st[1]),False),"yellow")]
    for p in pos:
        x,y=N[p] if isinstance(p,str) else p
        dz=-1.07 if p in('EL','ER') else 0
        out.append((ball(8).translate([x,y,ZC+dz]),"red"))
    return out
if __name__=="__main__":
    s=scene(('BL','BR'),(1,0)); w=scene(('EL','ER'),(1,1))
    pair("d1.png",s,w,draft=True,tilt=62,yaw=-12)
