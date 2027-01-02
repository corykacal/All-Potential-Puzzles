"""Draws the ship and the bottle at true size. x runs from the mouth into the bottle, z is up, y=0 is the back plate."""
import sys,os; H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")),H]
from sketch import *
from ship import Game
import ctypes, numpy as np
HU=17; T=5; GAP=.8; WALL=5; DEEP=26                      # hull height under the pivots, sail thickness, glass wall, depth of the bottle
def up(m): return m.rotate([90,0,0])                      # drawn flat, then stood up: the drawing plane is x,z and thickness grows toward the viewer (-y)
def slab(s,y0,t): return up(solid2(s,t,y0))
def smooth(s,r): return s.buffer(-r,16).buffer(2*r,16).buffer(-r,16)
def inside(B):
    from ship import _L; f=_L.cap_; f.restype=ctypes.c_double
    q=np.array([*B[:5],len(B[5]),*[v for d in B[5] for v in d]],'f8'); xs=np.linspace(0,B[3]-.01,260)
    return Polygon([(0,-HU)]+[(x,f(q.ctypes.data_as(ctypes.c_void_p),ctypes.c_double(x))) for x in xs]+[(B[3],-HU)])
def bottle(B):
    inn=inside(B); hn=B[1]; out=inn.buffer(WALL,24)-rect2(-50,-99,0,199); wall=out-inn
    lip=rect2(0,-HU-WALL-3,9,hn+WALL+3).buffer(1.5)-rect2(-9,-HU,19,hn)
    g=slab(unary_union([wall,lip]),0,DEEP)+slab(out,-3,3.01)
    foot=box(1,1,1)
    for x in (B[0]*.55,B[0]+34,B[3]-24): pass
    return g
def waves(B,S):
    """The sea: a low rail in front of the hull. It hides the keel and keeps the ship from being lifted out of the front."""
    L=B[3]; t=np.linspace(0,1,200); pts=[(x,-HU+7+1.6*math.sin(x/5.2)) for x in t*L]; return slab(Polygon([(0,-HU)]+pts+[(L,-HU)]),DEEP-4,4)
def hull(S,B):
    hn=B[1]; h=Polygon([(3,-HU+.6),(S-16,-HU+.6),(S-7,-HU+5),(S,-4),(S+.0,-1),(S-9,-5.5),(12,-5.5),(10,-.5),(0,-.5),(-.5,-3)])
    return smooth(h,1.0)
def ship(D,x,A,cols):
    p,L,w,pl,S,B=D; w=w if hasattr(w,'__len__') else [w]*len(p); o=[]
    o.append((slab(hull(S,B),2,DEEP-8).translate([x,0,0]),"red"))
    for i,a in enumerate(A):
        y=4+ (T+GAP)*pl[i]*1.0+1
        W=w[i]; l=L[i]; env=LineString([(W+2,0),(l-W,0)]).buffer(W,24)
        n=3 if l>44 else 2; cut=[rect2(2+(l-2)*k/n-.55,-99,2+(l-2)*k/n+.55,99) for k in range(1,n)]
        sail=env-unary_union(cut); pole=rect2(-2.4,-1.5,l-1,1.5).buffer(.8)
        R=lambda m:m.translate([p[i]+x,0,0])
        rot=lambda s:affinity.rotate(s,a,origin=(0,0))
        o.append((R(slab(rot(sail),y,T-1)),cols[i])); o.append((R(slab(rot(pole),y+.6,T)),"brown"))
        o.append((R(slab(disc2(3.2),2.2,DEEP-9)),"brown"))
    return o
def cork(B,inn):
    hn=B[1]; h=hn+HU-1; 
    c=slab(rect2(-10,-HU+.5,0,hn-.5).buffer(1.2),1,DEEP-3)+slab(rect2(-1,-HU+.8,5,hn-.8),1,DEEP-3); return c.translate([0 if inn else -16,0,0])
