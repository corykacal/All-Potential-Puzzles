import numpy as np, trimesh as tm, math, itertools
from shapely.geometry import Polygon, Point, box
from shapely import affinity as A
from shapely.ops import unary_union as U
S=36.;P=4.;D=4.2;C=.35
star=Polygon([(r*math.cos(t),r*math.sin(t)) for k in range(8) for r,t in [((13. if k%2==0 else 5.2),k*math.pi/4)]])
shapes=dict(star=star,disc=Point(0,0).buffer(9.9,48),square=box(-9,-9,9,9),
 plus=U([box(-12.3,-3.6,12.3,3.6),box(-3.6,-12.3,3.6,12.3)]),
 clover=U([Point(x*6.,y*6.).buffer(5.1,32) for x in(-1,1) for y in(-1,1)]+[box(-6,-6,6,6)]),
 flower=U([Point(0,0).buffer(7.5)]+[Point(8.6*math.cos(k*math.pi/4+math.pi/8),8.6*math.sin(k*math.pi/4+math.pi/8)).buffer(2.6,16) for k in range(8)]))
print({k:(round(v.area),round(max(math.hypot(*p) for p in v.exterior.coords),1)) for k,v in shapes.items()})
print("min uncovered area mm2 (and deepest overhang mm) over any yaw, shift +-1mm")
for a,b in itertools.permutations(shapes,2):
  pk=shapes[b].buffer(C,join_style=2,mitre_limit=2);best=(9e9,)
  for t in range(0,90,3):
    q=A.rotate(shapes[a],t,origin=(0,0))
    for dx in (-1,-.5,0,.5,1):
      for dy in (-1,-.5,0,.5,1):
        d=A.translate(q,dx,dy).difference(pk)
        if d.area<best[0]: best=(d.area,t,d)
  d=best[2];dep=max((Point(p).distance(pk) for g in (d.geoms if hasattr(d,'geoms') else [d]) for p in g.exterior.coords),default=0)
  print(f"{a:7s} in {b:7s} {best[0]:6.1f} {dep:.2f}", end=" | ")
  if b==list(shapes)[-1] or (a==list(shapes)[-1] and b==list(shapes)[-2]):print()
ex=lambda poly,h:tm.creation.extrude_polygon(poly,h)
cube=tm.creation.box((S-.3,)*3)
# truncate 8 vertices by 4.5 mm along edges
pts=[];h=(S-.3)/2;c=4.5
for s in itertools.product((-1,1),repeat=3):
  for i in range(3):
    p=[x*h for x in s];p[i]-=s[i]*c;pts.append(p)
cube=tm.convex.convex_hull(np.array(pts))
def pocket(name):
  m=ex(shapes[name].buffer(C,join_style=2,mitre_limit=2),D+1);m.apply_translation((0,0,-h-1));return m
R=tm.transformations.rotation_matrix
def pyr(x,y):
  m=tm.convex.convex_hull(np.array([(a*2.4,b*2.4,0) for a in(-1,1) for b in(-1,1)]+[(a*.8,b*.8,2.2) for a in(-1,1) for b in(-1,1)])+np.array([x,y,0.]));return m
posts=tm.boolean.union([pyr(x,y) for x in(-S/2,S/2,1.5*S) for y in(-S/2,S/2)],engine='manifold')
for n in shapes:
  worst={}
  body0=tm.boolean.difference([cube,pocket(n)],engine='manifold')
  peg=ex(shapes[n],P);peg.apply_translation((S,0,.001))
  for yaw in range(4):
   for ang in np.arange(0,90.1,2.5):
    # cube resting at x=S (pocket down), rolled back by ang about edge x=S/2
    b=body0.copy();b.apply_transform(R(yaw*math.pi/2,(0,0,1)));b.apply_translation((S,0,h+.001))
    b.apply_transform(R(-math.radians(ang),(0,1,0),(S-h,0,0)))
    for o,k in((peg,'peg'),(posts,'posts')):
      v=tm.boolean.intersection([b,o],engine='manifold').volume
      worst[k]=max(worst.get(k,0),v)
  print(n,'max overlap mm3 during tip',{k:round(v,4) for k,v in worst.items()})
# magnet force (coaxial 6x2 N35, Br 1.2) by cylindrical magnet energy via ring sheets
mu=4e-7*math.pi;Br=1.2;r=.003;L=.002
def Bz_disc(z): # axial field approx averaged -> use charge-sheet numerically
  return 0
g=[((i+.5)/12*.003,2*math.pi*k/24,((i+.5)/12*.003)*(.003/12)*(2*math.pi/24)) for i in range(12) for k in range(24)]
X=np.array([(a*math.cos(t),a*math.sin(t)) for a,t,w in g]);W=np.array([w for *_,w in g]);dd=((X[:,None]-X[None])**2).sum(-1)
def F(gap):
  f=0
  for s,z in((1,gap),(-2,gap+L),(1,gap+2*L)): f+=s*(Br*Br/(4*math.pi*mu)*(W[:,None]*W[None]*z/(dd+z*z)**1.5).sum())
  return f
for mm in(.8,1.,1.5,2.5,4.2,4.8,5,6):print('gap',mm,'mm force N',round(F(mm/1000),3))
