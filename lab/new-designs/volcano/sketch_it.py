"""Draw the sleeping volcano. Sizes in mm. Front view is the x-z plane, y goes into the mountain.
   python3 sketch_it.py [draft]"""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
from board import ROCK, T, W, FLAMES, START, WIN      # one board, shared with solve.py
C=12.0; X0=-W*C/2; B=-98.0                            # cell size, left edge of the hollow, foot of the mountain
LAVA,ROCKC,BACK="#ff5a14","#8b95a0","#2b3744"
up=lambda s,y=0:s.rotate([90,0,0]).translate([0,y,0]) # flat drawing stood up; its front face looks at the player
def plate(shape,thick,front): return up(solid2(shape,thick),front+thick)   # from y=front to y=front+thick
def flame2(w,h):
    a=w/2; t=np.linspace(0,1,30)
    k=min(1,h/16)
    pts=[(-a*.72,0),(a*.72,0),(a,h*.14),(a*.97,h*.32),(a*.70,h*.50),(a*.66,h*.72),(a*.25,h*.60),(a*.02,h*.99),(-a*.42,h*.74),(-a*.62,h*.50),(-a*.97,h*.34),(-a,h*.15)]
    return Polygon(pts).buffer(1.3,12).buffer(-2.0,12).buffer(.7,12)
# ---- outlines
hollow=rect2(X0,-7,-X0,T*C+40)
L=[(-60,T*C),(-63,T*C+5),(-66,T*C-6),(-65,62),(-71,48),(-72,30),(-80,12),(-81,-4),(-90,-22),(-92,-44),(-101,-62),(-103,-84),(-107,B)]
Rr=[(107,B),(104,-80),(98,-66),(95,-40),(86,-26),(84,-2),(77,10),(75,34),(68,46),(67,66),(62,T*C-8),(64,T*C+3),(59,T*C)]
out=Polygon([(-X0*-1,T*C)]+L+Rr+[(-X0,T*C)])
slotc=lambda h:B+13+h*C
slot=LineString([(0,slotc(0)),(0,slotc(T))]).buffer(3.4,16)
cells=[rect2(X0+c*C,r*C,X0+(c+1)*C,(r+1)*C) for r in range(T) for c in range(W) if ROCK[r][c]]
GAP=.4
walls=unary_union(cells+[out.difference(hollow)])
rocks=walls.buffer(.01).buffer(-GAP,join_style=2).buffer(-2).buffer(2).buffer(1.2).buffer(-1.2).intersection(out)
def faceted(seed=4):
    """Low slabs of stone on the lower face, so that it reads as a mountain."""
    return []
