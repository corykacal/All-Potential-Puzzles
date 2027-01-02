import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
from sketch_it import *
for H in (5.8,5.5,5.25,5.0):
  for w in (4.5,3.2,3.0,2.7):
    top=unary_union([LineString([N[u],N[v]]).buffer(H,join_style=2) for u,v in P.LANES if v not in('EL','ER')]+[arc(c,w) for c in(45,135,225,315)])
    k=5.0
    while not top.buffer(-k).is_empty: k+=.05
    b=top.buffer(-k+.06).centroid
    print(H,w,round(2*k,1),round(b.x),round(b.y))
