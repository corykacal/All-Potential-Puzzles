import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit"))); sys.path.insert(0,".")
from sketch import *
from eye0 import lune_x, sph
# ---- helmet: shells about x axis (visor) and about z axis (cheeks); gaze +Z in local frame, up = +Y
def helm(v1,v2,ck):
    P=[]
    face=sph(33); 
    eyes=join(ball(6).translate([-11,5,28]),ball(6).translate([11,5,28])); pup=join(ball(3).translate([-10,5,33]),ball(3).translate([10,5,33]))
    beak=Manifold.batch_hull([ball(4).translate([0,-8,30]),ball(1.5).translate([0,-12,42]),ball(4).translate([-8,-9,27]),ball(4).translate([8,-9,27])])
    P+=[(face,"lime"),(eyes,"white"),(pup,"black"),(beak,"orange")]
    slit=box(26,5,100).translate([-14,8,0])+box(26,5,100).translate([14,8,0])
    V=(lune_x(42,39,-4,62)-slit).rotate((-v1,0,0))
    W=(lune_x(38,35,-50,-6)-join([rod(1.8,80).translate([x,-y,0]) for x in range(-16,17,8) for y in (14,20,26)])).rotate((v2,0,0))
    R=lune_x(46,43,18,80).rotate((0,0,-90)).rotate((0,ck,0)); L=lune_x(46,43,18,80).rotate((0,0,90)).rotate((0,-ck,0))
    P+=[(V,"yellow"),(W,"teal"),(R,"red"),(L,"red")]
    back=(sph(50)-sph(46.5)).trim_by_plane((0,0,-1),0)
    crest=(solid2(disc2(62)-disc2(48),5,-2.5).rotate((0,90,0)).trim_by_plane((0,1,0),0)).trim_by_plane((0,0,-1),-8)
    neck=rod(34,20).rotate((90,0,0)).translate([0,-42,0]); base=rod(44,8).rotate((90,0,0)).translate([0,-60,0])
    P+=[(back,"navy"),(crest,"red"),(neck-sph(46.5),"navy"),(base,"navy")]
    return [(m.rotate((90,0,0)),c) for m,c in P]
pair("helm0.png",helm(0,0,0),helm(85,60,75),draft=True,tilt=14,yaw=-22)
# ---- scarab: flat leaves on pins
def ell(a,b,x=0,y=0): return affinity.translate(affinity.scale(disc2(1),a,b),x,y)
def scarab(el,wi,hd):
    P=[]
    body=ell(26,40,0,-8); legs=[path2([(s*18,y),(s*40,y+dy),(s*48,y+dy*2.2)],5) for s in (1,-1) for y,dy in ((16,10),(-6,2),(-24,-8))]
    P.append((solid2([body]+legs,5),"navy"))
    P.append((solid2(ell(9,26,0,-10),4.5,5),"yellow"))
    for s in (1,-1):
        wing=affinity.scale(ell(13,44,13,-20).difference(rect2(-60,-60,1,60)),s,1,origin=(0,0))
        W=solid2(wing,2.5,5.4); W=W.translate([-s*8,-18,0]).rotate((0,0,s*wi)).translate([s*8,18,0])
        P.append((W,"sky"))
        e=affinity.scale(ell(27,42,0,-9).intersection(rect2(.3,-60,60,18)),s,1,origin=(0,0))
        slot=affinity.scale(path2([(8,-20),(18,-20),(18,-2)],5).union(path2([(10,-36),(18,-20)],5)),s,1,origin=(0,0))
        E=solid2(e.difference(slot),3.5,8.3); E=E.translate([-s*14,-14,0]).rotate((0,0,s*el)).translate([s*14,14,0]); P.append((E,"teal"))
        P.append((rod(3.5,9).translate([s*14,14,5]),"grey"))
    P.append((solid2(ell(22,9,0,24),9,3),"navy")); 
    P.append((solid2([ell(13,8,0,35),path2([(-8,40),(-10,50),(-3,54)],4),path2([(8,40),(10,50),(3,54)],4)],8,3),"navy"))
    return P
pair("scarab0.png",scarab(0,0,0),scarab(62,80,0),draft=True,tilt=55,yaw=-15)
