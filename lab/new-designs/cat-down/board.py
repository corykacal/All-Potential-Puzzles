"""The shared geometry of Cat Down: lattice, branches, tree and cat outlines. Sizes in mm."""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit"))); sys.path.insert(0,"/root/w/scratch18")
from sketch import *
L=34.0; K=L/36                      # paw to paw, and the scale of the cat drawing
H=L*math.sqrt(3)/2
NODES=[((k-(c-1)/2)*L,r*H) for c,r in ((4,0),(5,1),(4,2),(3,3),(2,4)) for k in range(c)]
def near(p):
    for i,n in enumerate(NODES):
        if math.hypot(p[0]-n[0],p[1]-n[1])<1: return i
    return -1
ARCS=[]                             # (centre fork, end, end, first angle): 60 degrees of a circle of radius L
for c,(x,y) in enumerate(NODES):
    for d in range(0,360,60):
        a,b=(near((x+L*math.cos(math.radians(t)),y+L*math.sin(math.radians(t)))) for t in (d,d+60))
        if a>=0 and b>=0: ARCS.append((c,a,b,d))
BOARD=dict(arcs=[12,15,16,18,21,23,24,27,28,37,38,41,42,54,56,60,63,64],start=(14,13))   # start=(hind fork, front fork)
EXL,EXR=near((-L/2,0)),near((L/2,0))
NECK=2.8; SLOT=3.15; CAV=6.0; FRONT=5.7; HIND=4.7     # radii: neck, half slot, half cavity, front head, hind head
EDGE=-15.5; GROUND=-44.0            # lower edge of the crown, top of the grass
def arcline(i,n=40):
    c,a,b,d=ARCS[i]; x,y=NODES[c]
    return LineString([(x+L*math.cos(math.radians(d+60*k/n)),y+L*math.sin(math.radians(d+60*k/n))) for k in range(n+1)])
def slots(arcs,w,exits=True):
    s=[arcline(i).buffer(w,10) for i in arcs]
    if exits: s+=[LineString([NODES[e],(NODES[e][0],EDGE-12)]).buffer(w,10) for e in (EXL,EXR)]
    return unary_union(s)
def crown():
    hull=unary_union([Point(p).buffer(1) for p in NODES]).convex_hull.buffer(14)
    n=13; c=unary_union([hull]+[hull.exterior.interpolate(k/n,normalized=True).buffer(20) for k in range(n)]).buffer(4).buffer(-4)
    c=c-rect2(-200,-90,200,EDGE); c=max(getattr(c,"geoms",[c]),key=lambda g:g.area)
    return c.buffer(-10,24).buffer(10,24)
from lib import cat2,spline
def cat_outline():
    s,hc=cat2(36); return affinity.scale(s,K,K,origin=(0,0)),(hc[0]*K,hc[1]*K)
