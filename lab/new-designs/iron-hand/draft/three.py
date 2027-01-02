import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
# A: hand. fingers fold over palm round one axle; 0 closed, 1 open
def finger(L,col):
    f=join(rod(8,13,48).rotate([0,90,0]).translate([-6.5,0,0]), solid2(rounded(13,L,6),11).translate([0,L/2,-5.5]))
    return f
def hand(st):
    s=[(solid2(rounded(66,62,12),14).translate([0,-28,-20]),"navy"),(solid2(rounded(50,40,8),12).translate([0,-70,-19]),"navy")]
    xs=[-24,-8,8,24]; Ls=[46,52,48,38]
    for x,L,a in zip(xs,Ls,st[1:]):
        s.append((finger(L,0).rotate([0 if a else 180-8,0,0]).translate([x,3,0]),"yellow"))
    th=solid2(rounded(14,46,7),11).translate([0,20,-5.5])
    s.append((th.rotate([0,0,35 if st[0] else -75]).translate([-34,-44,8 if not st[0] else -8]),"orange"))
    s.append((ball(9).translate([0,-28,-2] if not st[1] else [0,-28,-2]),"red"))
    return s
up=lambda s:[(m.rotate([62,0,0]),c) for m,c in s]
film("hand.png",[up(hand(s)) for s in((0,0,0,0,0),(0,0,0,1,1)[::1],(0,1,1,0,0),(1,1,1,1,1),(1,0,0,0,0))],draft=True,tilt=18,yaw=-15)
# B: dragon egg / sleeping dragon: wings and tail fold
def dragon(w,j,t):
    body=join(ball(20).scale([1,1.5,.8]).translate([0,0,16]))
    s=[(body,"teal")]
    wing=solid2(Polygon([(0,-18),(10,24),(40,30),(34,10),(44,-4),(30,-12),(26,-26)]),3)
    for sg in(1,-1):
        m=wing if sg>0 else wing.mirror([1,0,0])
        s.append((m.rotate([0,-sg*(75 if w else -50),0]).translate([sg*8,0,31]) if 1 else m,"orange"))
    head=join(ball(10).translate([0,0,0]),box(14,20,7).translate([0,14,-2])); jaw=box(13,20,4).translate([0,13,-7]).rotate([-28 if j else 0,0,0])
    for m,c in((head,"teal"),(jaw,"red"),(ball(2.5).translate([7,6,5]),"yellow"),(ball(2.5).translate([-7,6,5]),"yellow")):
        s.append((m.rotate([0,0,0 if j else 0]).translate([0,38 if j else 30,30 if j else 12]),c))
    a=np.linspace(0,1,14); pts=[(0+ (30*math.sin(2.6*u) if not t else 0),-24-(34*u if t else 20*math.sin(2*u)),12+(26*u*u if t else 0)) for u in a]
    s.append((sweep_tube(pts,5),"teal")); s.append((rod(46,4),"navy")); return s
film("dragon.png",[dragon(0,0,0),dragon(1,1,1)],draft=True,tilt=30,yaw=140)
