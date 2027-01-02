import sys; sys.path.insert(0,'/home/user/work/lantern/final/attack/escape')
from pair import *
import trimesh, manifold3d as m3
def man(v):
    m=trimesh.Trimesh(v.reshape(-1,3),np.arange(len(v)*3).reshape(-1,3),process=True); m.merge_vertices(); return m3.Manifold(m3.Mesh(m.vertices.astype(np.float32),m.faces.astype(np.uint32)))
b=Board('/tmp/w_escape/stl/seed9_medium'); L=b.L; c=man(moved(b.mesh['core'],-hole(L,2,0))); low=man(moved(b.mesh['wheel2'],-hole(L,2,0)))
for phi in (0,40):
  base=None
  for e in (0,.5,1,1.5,2,2.5,3):
    best=9e9
    for sx in (-.45,-.2,0,.2,.45):
        w=man(moved(b.mesh['wheel1'],phi-hole(L,1,0),(sx,0,8.3*np.sin(np.radians(e))+.01),(0,e,48))); best=min(best,((w^c).volume(),(w^low).volume(),sx))
    print(phi,e,'overlap core, floor below, shift',best)
