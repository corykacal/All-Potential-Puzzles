import sys, numpy as np, trimesh
S="/home/user/work/lantern/final/cad/out/seed9_medium/stl/"
import json
names=["base","core","ring","roof","door","wheel0","wheel1","wheel2","wheel3","bar0","bar1","bar2","gem"]
for n in names:
    m=trimesh.load_mesh(S+n+".stl"); print(f"{n:7s} watertight {m.is_watertight} vol {m.volume/1000:7.2f} cm3 area {m.area/100:7.1f} cm2 com {np.round(m.center_mass,2)} bounds {np.round(m.bounds,2).tolist()}")
