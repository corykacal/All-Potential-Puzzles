import sys,trimesh,numpy as np,manifold3d as m
sys.path.insert(0,"/home/user/work/shared")
from check import to_manifold
from shapely.geometry import Polygon
from shapely.ops import unary_union
import shapely
D="/home/user/work/lantern/final/cad/out/seed9_medium/stl"
w=to_manifold(trimesh.load_mesh(D+"/wheel0.stl"))
bb=w.bounding_box();print(bb)
z0=72
def sec(M,z):
    cs=M.slice(z); ps=[Polygon(p) for p in cs.to_polygons()]
    out=Polygon()
    for p in ps: out=out.symmetric_difference(p.buffer(0))
    return out
pk=60*5+30
for z in (0.01,0.3,0.5,0.99,1.01,1.5,5.5,5.7,9.1,18.7,18.8,20,23.9,23.99):
    s=shapely.affinity.rotate(sec(w,z0+z),-pk,origin=(0,0)); print(z,round(s.area,1),[round(v,1) for v in s.bounds],len(getattr(s,'geoms',[s])))
v=w.volume()
# centre of mass
t=trimesh.load_mesh(D+"/wheel0.stl");c=t.center_mass;a=np.radians(-pk);print("com in pocket frame",c[0]*np.cos(a)-c[1]*np.sin(a),c[0]*np.sin(a)+c[1]*np.cos(a),c[2]-z0,"vol",t.volume)
