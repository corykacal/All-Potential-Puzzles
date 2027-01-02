import sys,json,trimesh,numpy as np,shapely
sys.path.insert(0,"/home/user/work/shared")
from check import to_manifold
from printability import section
D="/home/user/work/lantern/final/cad/out/seed9_medium/stl"
L=json.load(open("/home/user/work/lantern/final/logic/layouts/seed9_medium.json"))
M={n:to_manifold(trimesh.load_mesh(f"{D}/{n}.stl")) for n in "wheel0 wheel0_flex wheel3 base roof core core_flex bar0 bar1 bar2 ring ring_flex".split()}
def runs(a,ok):
    out=[];s=None
    for x,o in zip(a,ok):
        if o and s is None:s=x
        if not o and s is not None: out.append((s,p));s=None
        p=x
    if s is not None:out.append((s,p))
    return out
pk=60*L["pocket"][0]+30
print("bore wall of wheel0 at r=6.9 (pocket frame angles)")
a=np.arange(-180,180,1.0)
for z in (0.05,0.5,3,8.9,9.5,15,18,19,21,23.9):
    s=section(M["wheel0"],72+z); P=shapely.points(6.95*np.cos(np.radians(a+pk)),6.95*np.sin(np.radians(a+pk)))
    print(z,runs(a,shapely.contains(s,P)))
for n,zs in (("base",[-0.05,-0.4,-1,-7.9,-8.1,-15,-24,-24.3,-26]),("roof",[95.7,95.95,96.05,96.35,96.45,97,100,113.9])):
    print(n)
    for z in zs:
        s=section(M[n],z)
        for r in (6.0,6.35,7.5,9,10,12):
            P=shapely.points(r*np.cos(np.radians(a)),r*np.sin(np.radians(a))); print("  z",z,"r",r,[tuple(map(int,q)) for q in runs(a,shapely.contains(s,P))])
for n in ("core","bar0","ring"):
    print(n,M[n].bounding_box())
