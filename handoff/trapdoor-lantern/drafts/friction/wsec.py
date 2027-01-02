# where the wheel touches its neighbours: hub faces, bore arcs, leaves
import sys, numpy as np, trimesh, shapely
sys.path.insert(0,"/home/user/work/shared")
from check import to_manifold
from printability import section
S="/home/user/work/lantern/final/cad/out/seed9_medium/stl/"
m={n:to_manifold(trimesh.load_mesh(S+n+".stl")) for n in ("wheel0","wheel1","wheel2","wheel3","base","roof","core")}
import math
def ringstat(a):  # contact area between two flat faces: area, friction radius = mean of r over the area, min and max r
    if a.is_empty or a.area<0.01: return None
    g=0.1; x0,y0,x1,y1=a.bounds; X,Y=np.meshgrid(np.arange(x0,x1,g),np.arange(y0,y1,g)); ok=shapely.contains_xy(a,X,Y); r=np.hypot(X[ok],Y[ok]); return dict(area=round(a.area,1),mean_r=round(float(r.mean()),2),rmin=round(float(r.min()),2),rmax=round(float(r.max()),2))
rot=lambda g,a: shapely.affinity.rotate(g,a,origin=(0,0))
import shapely.affinity
tops={"wheel0":96,"wheel1":72,"wheel2":48,"wheel3":24}
for up,lo,z in (("roof","wheel0",96.0),("wheel0","wheel1",72.0),("wheel1","wheel2",48.0),("wheel2","wheel3",24.0),("wheel3","base",0.0)):
    for eps in (0.02,):
        A=section(m[up],z+eps); B=section(m[lo],z-eps)
        out=[]
        for t in (0,30,60,90,120,180,240,300):
            c=A.intersection(rot(B,t)) if up!="wheel3" else rot(A,t).intersection(B)
            out.append((t,ringstat(c)))
        print(up,"on",lo); [print("   turn",t,s) for t,s in out]
