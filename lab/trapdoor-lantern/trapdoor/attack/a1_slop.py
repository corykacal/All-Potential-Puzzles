"""Attack 1: move all four plates at once, continuously, with slop. 4-D flood of (h0,h1,v0,v1).
Each pin may stray s mm beyond its nominal free region (slop box). Compare with the click graph."""
import json,sys,numpy as np
from scipy.ndimage import label
from shapely.geometry import Polygon,MultiPolygon,Point
from shapely.ops import unary_union
from shapely import contains_xy
def poly(ps):
    out=None
    for p in sorted((Polygon(q) for q in ps),key=lambda p:-p.area):
        out=p if out is None else (out.difference(p) if out.contains(p.representative_point()) else out.union(p))
    return out
name=sys.argv[1]; m=json.load(open(f"build_{name}/model.json")); d=m["dims"]; L=m["layout"]; n=L["n"]; P=d["pitch"]
home=tuple(L["home"]); reach={tuple(s) for s in m["reach"]}
# slop a pose can reach, from the guide gaps (pins on |x|=Ax, |y|=Ay+-half)
g=d["guide"]; yh=g/d["hx"]; yv=g/d["vy"]
lat=g; lon_h=yh*(d["Ay"]+d["half"]); lon_v=yv*(d["Ax"]+d["half"]); tilt=(d["vGap"]+d["lidGap"])/(d["edge"]-d["seamHalf"])*5.5*2
sx=lat+lon_h+tilt; sy=lat+lon_v+tilt
print(name,f"yaw deg h {np.degrees(yh):.2f} v {np.degrees(yv):.2f}; stray beyond nominal: x {sx:.2f} y {sy:.2f} mm")
step=.4; ax=np.arange(-12.8,12.81,step); N=len(ax)
edges={k:{frozenset((tuple(a),tuple(b))) for a,b in M["edges"]} for k,M in L["mazes"].items()}
def legal(s,t):
    a=[i for i in range(4) if s[i]!=t[i]]
    if len(a)!=1: return False
    a=a[0]
    for o in (0,1):
        i,j=(a,o) if a<2 else (o,a-2)
        if frozenset(((n-1-s[i],s[2+j]),(n-1-t[i],t[2+j]))) not in edges[f"h{i}v{j}"]: return False
    return True
def run(s):
    F={}
    for k,ps in m["slots"].items():
        fr=poly(ps).buffer(-d["pinD"]/2,32)
        fr=fr.buffer(s,32) if s>=0 else fr
        A,B=np.meshgrid(ax,ax,indexing="ij")           # h disp a (east +), v disp b (south +)
        F[k]=contains_xy(fr.buffer(1e-6),-A,-B)         # pin in plate frame: x=-a, y(north)=-b
    f=(F["h0v0"][:,None,:,None]&F["h0v1"][:,None,None,:]&F["h1v0"][None,:,:,None]&F["h1v1"][None,:,None,:])
    lab,_=label(f); st=tuple(int(round((x*P-d["half"]+12.8)/step)) for x in L["start"]); hm=tuple(int(round((x*P-d["half"]+12.8)/step)) for x in home)
    c=lab==lab[st]; assert lab[st]>0
    cell=np.clip(np.round((ax+d["half"])/P),0,n-1).astype(int)
    idx=[np.round((np.arange(n)*P-d["half"]+12.8)/step).astype(int)]*4
    got={tuple(q) for q in np.argwhere(c[np.ix_(*idx)])}
    bad=set()
    for a in range(4):
        u=[slice(None)]*4; v=u.copy(); u[a]=slice(0,-1); v[a]=slice(1,None)
        both=c[tuple(u)]&c[tuple(v)]; ch=np.nonzero(cell[:-1]!=cell[1:])[0]
        for i in ch:
            w=np.argwhere(np.take(both,i,axis=a))
            if len(w)==0: continue
            w=np.unique(cell[w],axis=0)
            for q in w:
                s0=list(q[:a])+[cell[i]]+list(q[a:]); s1=s0.copy(); s1[a]=cell[i+1]
                if not legal(tuple(map(int,s0)),tuple(map(int,s1))): bad.add((tuple(map(int,s0)),tuple(map(int,s1))))
    return len(got),len(got-reach),len(bad),bool(c[hm])
for s in (0,.4,.8,1.0,1.3,1.6,2.0,2.4,2.8,3.2,3.6):
    r=run(s); print(f"stray {s:.1f}: lattice states {r[0]} (graph {len(reach)}), extra {r[1]}, illegal boundary crossings {r[2]}, home {r[3]}",flush=True)
