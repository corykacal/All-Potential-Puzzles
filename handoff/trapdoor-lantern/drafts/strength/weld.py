import trimesh,numpy as np,json
from manifold3d import Manifold,Mesh
from shapely.geometry import Polygon,box
L=json.load(open('/home/user/work/lantern/final/logic/layouts/seed9_medium.json'))
for i in range(4):
    m=trimesh.load(f'/home/user/work/lantern/final/cad/out/seed9_medium/stl/wheel{i}.stl'); m.merge_vertices()
    s=Manifold(Mesh(np.asarray(m.vertices,np.float32),np.asarray(m.faces,np.uint32))).rotate((0,0,-(60*L['pocket'][i]+30))).translate((0,0,-(3-i)*24))
    def sl(z):
        g=None
        for p in sorted([Polygon(p) for p in s.slice(z).to_polygons()],key=lambda p:-p.area):
            g=p if g is None else (g.difference(p) if g.contains(p.representative_point()) else g.union(p))
        return g
    a,b=sl(8.9),sl(9.1); leaf=b.intersection(box(-15.2,5.55,3.7,7.15)); w=leaf.intersection(a)
    print(i,'leaf area at 9.1',round(leaf.area,2),'on hub at 8.9',round(w.area,2),[round(x,2) for x in w.bounds] if w.area else '', 'slab 9.005:',round(sl(9.005).intersection(box(-15.2,5.55,3.7,7.15)).area,2))
