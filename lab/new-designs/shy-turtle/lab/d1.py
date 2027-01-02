import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
import numpy as np
def superell(a,b,n=2.6,k=160):
    t=np.linspace(0,2*math.pi,k,endpoint=False)
    c,s=np.cos(t),np.sin(t)
    return Polygon(np.c_[a*np.sign(c)*abs(c)**(2/n), b*np.sign(s)*abs(s)**(2/n)])
P=8; Y0=10
def turtle(h,cols):
    """h in mm of sweep"""
    sc=[]
    rim=superell(72,60); top=superell(58,48,2.9)
    # shell: loft by hull
    outer=Manifold.batch_hull([solid2(rim,3,13),solid2(top,4,27)])
    inner=Manifold.batch_hull([solid2(rim.buffer(-3),3,12.9),solid2(top.buffer(-3),1,26)])
    shell=outer-inner
    slots=[]
    for sx in (1,-1):
        for sy in (1,-1):
            def pt(c,l): return (sx*(6+c*P), sy*(Y0+l*P))
            for a,b in [((0,0),(2,0)),((1,0),(1,2)),((1,2),(3,2)),((2,2),(2,3)),((3,2),(3,0)),((3,0),(4.2,0)),((4.2,0),(4.2,4.4)),((0,0),(0,1))]:
                slots.append(path2([pt(*a),pt(*b)],5))
    shell=shell-solid2(unary_union(slots),40,0)
    sc.append((shell,"#3d5a52"))
    belly=solid2(rim.buffer(-4),4,0)+join([solid2(Point(x,y).buffer(4),12,2) for x,y in [(0,54),(0,-54)]])
    sc.append((belly,"#d8c79a"))
    # head
    G="#8bbf3f"
    hx=40+h
    neck=Manifold.batch_hull([ball(8).translate([hx-10,0,13]),ball(8.5).translate([hx+14,0,14])])
    hd=Manifold.batch_hull([ball(11).translate([hx+20,0,15]),ball(8).translate([hx+31,0,13.5])])
    sc.append((neck+hd,G))
    for s in (1,-1): sc.append((ball(2.6).translate([hx+29,s*6.6,18]),"black"))
    for (sx,sy),c in zip([(1,1),(1,-1),(-1,1),(-1,-1)],cols):
        x=sx*(6+c*P); y=sy*(Y0+h)
        knob=rod(2.2,20).translate([x,y,14])+rod(4,4,r2=3.4).translate([x,y,32])
        leg=Manifold.batch_hull([ball(6).scale([1,1,.7]).translate([x,y,10]),ball(8).scale([1,1,.7]).translate([x+sx*3,y+sy*34,10])])
        foot=Manifold.batch_hull([ball(8).scale([1,1,.7]).translate([x+sx*3,y+sy*34,10]),ball(9).scale([1.3,1,.6]).translate([x+sx*10,y+sy*46,8])])
        sc.append((leg+foot+knob,G))
    t=Manifold.batch_hull([ball(5).translate([-50-h*.5,0,10]),ball(1.5).translate([-78-h*.5,0,8])])
    sc.append((t,G))
    return sc
pair("d1.png",turtle(0,[0,1,1,2]),turtle(36,[4.2]*4),draft=True,tilt=48,yaw=40)
