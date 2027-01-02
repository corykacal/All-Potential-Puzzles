"""Draws pair.png and how.png with true sizes and tests the key contacts. Add 'draft' for a quick look."""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
import solve as P
a,R,AL,N=P.a,P.R,P.AL,P.N
ZF,ZC,ZT,ZB=3.0,11.0,18.2,19.8      # floor top, ruby centre, top of the board, underside of the bones
EYES=[N['EL'],N['ER']]; UP=3.0      # the eye floors stand 3 mm higher, up a ramp
HALF=5.8                            # half the open slot above a lane: 11.6 mm open, ruby 16 mm
def arc(c,w): return LineString([(R*math.cos(math.radians(c-AL+2*AL*i/16)),R*math.sin(math.radians(c-AL+2*AL*i/16))) for i in range(17)]).buffer(w)
def lane_cut(ln):
    p=[solid2(ln.buffer(8.8,16),10.91,ZF)]
    p+=[solid2(ln.buffer(8.8-3.0*(i+1)/8,16,join_style=2 if i>2 else 1),3.55/8+.01,ZF+10.9+3.55*i/8) for i in range(8)]   # roof lips at 40 degrees from upright
    return join(p+[solid2(ln.buffer(HALF,16,join_style=2),20,ZF+14.4)])
def eye_ramp():                       # black ramp and floor under each eye, with a 1.1 mm cup that holds the ruby
    f=lambda y:0 if y<66 else min(UP,(y-66)*UP/11)
    y=[66+k*.5 for k in range(23)]
    w=Manifold.extrude(CrossSection([np.array([(66,ZF-.3)]+[(93.5,ZF-.3),(93.5,ZF+UP)]+[(77,ZF+UP)])]),17.2).rotate([90,0,90]).translate([-8.6,0,0])
    return join([(w-rod(4,20,48).translate([0,N['EL'][1],ZF+UP-1.6])).translate([x,0,0]) for x,_ in EYES])
def tunnel(ln): return lane_cut(ln)-solid2(ln.buffer(30),60,ZF+16.5)
def eye_cut():
    p=[tunnel(LineString([(x,66+11*k/8),(x,84 if k==8 else 66+11*(k+1)/8+.5)])).translate([0,0,UP*k/8]) for x,_ in EYES for k in range(9)]
    return join(p)
def skull2():
    cr=affinity.scale(Point(0,95).buffer(1,64),49,40)
    ch=Polygon([(-44,88),(-38,63),(-27,56),(27,56),(38,63),(44,88)])
    jaw=Polygon([(-25,64),(-24,42),(-17,30),(17,30),(24,42),(25,64)])
    return unary_union([cr,ch,jaw]).buffer(-4).buffer(8).buffer(-4)
def board2(): return unary_union([Point(0,50).buffer(91,64),rounded(182,120,14).buffer(0) if False else affinity.translate(rounded(182,120,12),0,-10)])
def bone(lower,Z=ZB):
    body=unary_union([rect2(-R,-4.6,R,4.6)]+[Point(s*(R+2.5),t*5.6).buffer(6.6,24) for s in(1,-1) for t in(1,-1)]).buffer(-2).buffer(5).buffer(-3)
    m=join([solid2(body.buffer(-d),8.6-z0,Z) for d,z0 in((0,2.6),(.4,1.7),(1.0,1.0),(1.8,.4),(2.8,0))])
    m=m-rod(13.5,12).translate([0,0,Z-1]); dz=0 if lower else 4.5
    m=join(m,rod(12.9,4.1).translate([0,0,Z+dz]),solid2(rect2(-16,-4.6,16,4.6),4.1,Z+dz))-rod(4.95,60)
    return join([m]+[rod(4,Z+1-ZF-2).translate([s*R,0,ZF+2]) for s in(1,-1)])
BONE=[bone(True),bone(False)]
def deg(k,b): return math.degrees(P.angle(k,b))
def board():
    low=[(u,v) for u,v in P.LANES if v not in('EL','ER')]
    cut=join(lane_cut(unary_union([LineString([N[u],N[v]]) for u,v in low]+[LineString([(x,a),(x,66)]) for x,_ in EYES])),eye_cut(),solid2([arc(c,4.5) for c in(45,135,225,315)],40,ZF+1),
      join([rod(7.5,40).translate([x,y,ZF]) for x,y in EYES]))
    sk=skull2(); at=lambda s:join([s.translate([x,y,0]) for x,y in EYES])
    dome=join([solid2(affinity.scale(Point(0,97).buffer(1,64),46.5-d,36.5-d).intersection(rect2(-60,67.5,60,150)).buffer(-1).buffer(1),h,ZT) for d,h in((0,3.2),(.5,4.1),(1.3,4.9),(2.6,5.7),(4.5,6.2))])
    skull=join(solid2(sk,ZT+.9-ZF,ZF),dome)-cut-at(rod(16.2,40).translate([0,0,ZF+17.0]))-at(rod(11,40))
    nose=Polygon([(0,82),(-5.5,68),(-1,70),(1,70),(5.5,68)]).buffer(1)
    gum=[rect2(x-.7,31,x+.7,65) for x in(-11,-3.7,3.7,11)]
    skull=skull-solid2(nose,20,ZT-2)-solid2(gum,9,ZT-.6)
    ring=at(revolve2([(7.5,ZF+16),(7.5,ZF+17.3),(15.2,ZT+6.25),(16.2,ZT+6.25),(16.2,ZF+17.1),(11,ZF+17.1),(11,ZF),(8.8,ZF),(8.8,ZF+15)]))-eye_cut()
    post=join(rod(4.6,ZB+8.7-ZF).translate([0,0,ZF]),revolve2([(0,ZB+8.9),(8,ZB+8.9),(8,ZB+10),(6,ZB+11.6),(0,ZB+11.6)]))
    bd=board2(); plate=solid2(bd,ZT-ZF,ZF)-solid2(sk,60,ZF)-cut
    return [(solid2(bd,ZF),"grey"),(plate,"navy"),(skull,"white"),(ring,"black"),(solid2(nose.buffer(-.05),.3,ZT-2),"black"),(eye_ramp(),"black"),(post,"navy")]
B=board()
def scene(pos,th):
    out=list(B)+[(BONE[k].rotate([0,0,th[k]]),"yellow") for k in(0,1)]
    for p in pos:
        x,y=N[p] if isinstance(p,str) else p
        out.append((ball(8).translate([x,y,ZC+(UP-1.07 if p in('EL','ER') else 0)]),"red"))
    return out
def st(b): return deg(0,b[0]),deg(1,b[1])
if __name__=="__main__":
    dr='draft' in sys.argv; r=P.explore(P.START,P.moves,P.won)
    solid=join([m for m,c in B]); t1,t0=deg(1,1),deg(1,0)
    rub=lambda p:ball(7.95).translate([p[0],p[1],ZC+.05]); bn=lambda k,t:BONE[k].rotate([0,0,t])
    print("bones against the board and each other, worst overlap mm3:",round(max(clash(bn(k,deg(k,0)+d*(deg(k,1)-deg(k,0))/12),solid) for k in(0,1) for d in range(13)),2),
      round(max(clash(bn(0,deg(0,x)),bn(1,deg(1,y))) for x in(0,1) for y in(0,1)),2))
    lane=lambda u,v:(lambda m,t:m.translate([(N[v][0]-N[u][0])*t,(N[v][1]-N[u][1])*t,0]))
    for u,v in P.LANES:
        if v not in('EL','ER') and sweep(rub(N[u]),[solid],lane(u,v)) is not None: print("ruby rubs in lane",u,v)
    print("ruby leaves corner upper left to the right, bone swung across: hits at",sweep(rub(N['TL']),[bn(1,t0)],lane('TL','tl')),"of the lane; bone swung away:",sweep(rub(N['TL']),[bn(1,t1)],lane('TL','tl')))
    top=unary_union([LineString([N[u],N[v]]).buffer(HALF,join_style=2) for u,v in P.LANES if v not in('EL','ER')]+[arc(c,4.5) for c in(45,135,225,315)])
    k=6.0
    while not top.buffer(-k).is_empty: k+=.05
    print("widest ball that could leave through the slots: %.1f mm, ruby 16 mm"%(2*k))
    lift=lambda z:round(clash(ball(8).translate([-19,-a,ZC+z]),solid),1)
    print("lifting a ruby out of its lane, overlap at 0.3, 1 and 2 mm up:",lift(.3),lift(1),lift(2))
    print("lifting a ruby at a corner, 2 mm up:",round(clash(ball(8).translate([-a,-a,ZC+2]),solid),1))
    w=bn(1,t1); print("other ruby rests in the corner while the bone swings past, overlap:",round(max(clash(bn(1,t0+(t1-t0)*i/12),rub(N['TL'])) for i in range(13)),2))
    eye=lambda y:ball(7.95).translate([-19,y,ZC+.1+(0 if y<66 else min(UP,(y-66)*UP/11))+.15])
    print("ruby up the ramp into the eye, overlap:",[round(clash(eye(y),solid),1) for y in range(54,82,3)])
    if 'check' in sys.argv: sys.exit()
    pair("pair.png",scene(('bl','br'),st((1,1))),scene(('EL','ER'),st((1,1))),draft=dr,tilt=64,yaw=-10,zoom=1.03)
    L=N['L']; A0=deg(0,1)
    film("how.png",[scene((L,'br'),(A0,t1)),scene(('TL','br'),(A0,t0)),scene(('TL','BR'),(A0,t1)),scene(('tl','BR'),(A0,t1))],draft=dr,tilt=72,yaw=0,zoom=1.03,size=(460,400) if dr else (760,800))
