import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
import numpy as np, math
N=128
def sph(r): return Manifold.sphere(r,N)
def d2(v): return tuple(v)
def lune_x(r1,r0,a,b):
    """shell between elevations a..b (deg) turned about X; elevation 0 = +Z, positive toward +Y"""
    s=sph(r1)-sph(r0)
    # keep elevation >= a : normal n with n.p>=0
    A=math.radians(a);B=math.radians(b)
    # point at elev t: (0,sin t,cos t)
    s=s.trim_by_plane((0,math.cos(A),-math.sin(A)),0)
    s=s.trim_by_plane((0,-math.cos(B),math.sin(B)),0)
    return s
def rotz(m,d): return m.rotate((0,0,d))
def peg(el,az,r0,r1,r=2.6):
    # direction on upper lid: rotate about x
    p=rod(r,r1-r0,32).translate([0,0,r0])
    return p.rotate((0,az,0)).rotate((-el,0,0))
def scene(up,lo,le,ri,w=50):
    R=40
    parts=[]
    eye=sph(33)
    iris=(sph(33.6)^rod(21,60)).trim_by_plane((0,0,1),5)
    slit=sph(34.0)^solid2(Polygon([(0,19),(4.2,8),(5.2,0),(4.2,-8),(0,-19),(-4.2,-8),(-5.2,0),(-4.2,8)]).buffer(.8),60)
    parts+=[(eye,"#f6e9b8"),(iris-slit,"yellow"),(slit,"black")]
    U=lune_x(37.5,34.6,0,w).rotate((-up,0,0)); L=lune_x(37.5,34.6,-w,0).rotate((lo,0,0))
    pu=join(peg(7,-26,36,44),peg(7,26,36,44)).rotate((-up,0,0))
    pl=join(peg(-7,-26,36,44),peg(-7,26,36,44)).rotate((lo,0,0))
    parts+=[(U,"teal"),(L,"teal"),(pu,"yellow"),(pl,"yellow")]
    Ri=lune_x(41.5,38.2,0,w).rotate((0,0,-90)); Le=lune_x(41.5,38.2,0,w).rotate((0,0,90))
    # cut a few channels
    ch=[]
    for s in (1,-1):
        for az in np.linspace(-4,34,16):
            ch.append(peg(s*10,az,30,50,3.2))
        for el in np.linspace(10,44,12): ch.append(peg(s*el,14,30,50,3.2))
    ch=join(ch)
    Ri=(Ri-ch).rotate((0,ri,0)); Le=(Le-ch.rotate((0,0,180))).rotate((0,-le,0))
    parts+=[(Ri,"red"),(Le,"red")]
    fr=(rod(62,30,96).translate([0,0,-4])^sph(64))-sph(42.3)-rod(34,60)
    fr=fr-box(200,200,50).translate([0,0,-52])
    parts.append((fr,"navy"))
    return [(m.rotate((58,0,0)),c) for m,c in parts]
pair("eye0.png",scene(0,0,0,0),scene(50,50,50,50),draft=True,tilt=20,yaw=-15)
