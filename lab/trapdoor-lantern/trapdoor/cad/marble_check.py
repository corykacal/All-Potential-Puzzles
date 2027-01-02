"""Marble against the real jaws (horizontal slices of asm/*.stl; run export.js first).
1. held at every non-home combination of stops   2. how close to home it is let go   3. can friction lock it on the way?
A ball centred at height z needs, in each slice, the radius of its own cross-section there."""
import os; os.environ["OMP_NUM_THREADS"]="1"
import json, itertools, sys, numpy as np, trimesh, shapely
from shapely.geometry import Polygon, box
from shapely.affinity import translate
from scipy.optimize import linprog
from manifold3d import Manifold, Mesh
H=os.path.dirname(os.path.abspath(__file__)); man=json.load(open(H+"/out/manifest.json")); d=man["dims"]; L=man["layout"]
R=d["rb"]; n=L["n"]; P=d["pitch"]; N=["h0","h1","v0","v1"]; AX=[(1,0),(1,0),(0,-1),(0,-1)]; home=[k*P-d["half"] for k in L["home"]]
def poly(ps):
    out=None
    for p in sorted((Polygon(q) for q in ps),key=lambda p:-p.area): out=p if out is None else (out.difference(p) if out.contains(p.representative_point()) else out.union(p))
    return out
S=[]                                                   # (plate, z from, z to, outline near the seam, plate at home)
for i,k in enumerate(N):
    m=trimesh.load(f"{H}/asm/{k}.stl"); m.merge_vertices(); M=Manifold(Mesh(np.asarray(m.vertices,np.float32),np.asarray(m.faces,np.uint32)))
    zz=[d["zh"],d["zh"]+d["jawLip"]]+[d["zh"]+d["jawLip"]+(d["hIn"]-d["jawLip"])*t/5 for t in range(1,6)] if i<2 else [d["z0"],d["zv"]-2,d["zv"]-1.5,d["zv"]-1,d["zv"]]
    for a,b in zip(zz,zz[1:]):
        g=poly(M.slice((a+b)/2).to_polygons()).intersection(box(-70,-11,70,11) if i<2 else box(-11,-70,11,70))
        g=translate(g,AX[i][0]*home[i],AX[i][1]*home[i]); shapely.prepare(g); S.append((i,a,b,g))
need=lambda z,a,b:np.sqrt(max(0,R*R-max(a-z,0,z-b)**2))
def room(xy,z,off):                                    # spare room round a ball centred at (xy, z); below 0 it would overlap
    m=np.full(len(xy),9.)
    for i,a,b,g in S:
        q=need(z,a,b)
        if q>0: m=np.minimum(m,shapely.distance(g,shapely.points(xy-np.array(AX[i])*off[i]))-q)
    return m
def best(z,off,stages):
    c=np.zeros(2); v=-9
    for r,s in stages:
        a=np.arange(-r,r+s/2,s); X,Y=np.meshgrid(a,a); g=np.c_[X.ravel(),Y.ravel()]+c; D=room(g,z,off); k=D.argmax(); c,v=g[k],D[k]
    return v,c
FINE=((.9,.15),(.15,.03),(.03,.006))
def neck(off,stages=FINE,step=.3):                     # tightest place on the way down: 0 or more means it falls
    lo=9
    for z in np.arange(d["zj"]+1,d["zv"]-1.6,-step):
        lo=min(lo,best(z,off,stages)[0])
        if lo<-.5: break
    return lo
def rest(off):                                         # where the ball sits; None if it falls
    z=d["restZ"]+1; W=((3,.5),(.5,.1),(.1,.02),(.02,.004)); c=np.zeros(2)
    for s in (.5,.1,.02,.004):
        while z>d["zv"]-1:
            v,q=best(z-s,off,W)
            if v<-.001: break
            z-=s; c=q
        else: return None
    return np.array([*c,z])
def contacts(C,off):
    out=[]
    for i,a,b,g in S:
        q=need(C[2],a,b)
        if q<=0: continue
        e=shapely.segmentize(translate(g,AX[i][0]*off[i],AX[i][1]*off[i]).boundary,.1); p=shapely.get_coordinates(e); p=p[np.hypot(*(p-C[:2]).T)<q+.012]
        while len(p): w=np.array([C[0]-p[0][0],C[1]-p[0][1],C[2]-np.clip(C[2],a,b)]); out.append((N[i],w/np.linalg.norm(w))); p=p[np.hypot(*(p-p[0]).T)>1]
    return out
def lock_mu(ns):                                       # least friction at which the contacts can squeeze the ball tight by themselves
    def feas(mu):
        W=[]
        for x in ns:
            a=np.cross(x,[0,0,1.]); a=a/np.linalg.norm(a) if np.linalg.norm(a)>1e-6 else np.array([1.,0,0]); b=np.cross(x,a)
            for t in np.arange(12)*np.pi/6: f=x+mu*(np.cos(t)*a+np.sin(t)*b); W.append(np.r_[f,np.cross(-x,f)])
        W=np.array(W).T; return linprog(np.zeros(W.shape[1]),A_eq=np.r_[W,np.ones((1,W.shape[1]))],b_eq=np.r_[np.zeros(6),1],method="highs").status==0
    if len(ns)<2 or not feas(2): return 9.
    lo,hi=0,2
    while hi-lo>.01: m=(lo+hi)/2; lo,hi=(lo,m) if feas(m) else (m,hi)
    return round(hi,2)
if __name__=="__main__":
    res={}; w=(-9,None)
    for s in itertools.product(range(n),repeat=4):
        if list(s)==L["home"]: continue
        v=neck([(s[i]-L["home"][i])*P for i in range(4)],((3,.3),),.5)+.21; w=max(w,(float(v),s))           # +0.21: most a 0.3 grid can miss
    res["held_at_other_stops"]=dict(combinations=n**4-1,loosest_room_mm=round(w[0],2),at=w[1],ok=w[0]<0); print(res,flush=True)
    rel={}
    for i,sg in itertools.product(range(4),(1,-1)):
        lo,hi=0.,3.
        while hi-lo>.02: m=(lo+hi)/2; o=[0]*4; o[i]=sg*m; lo,hi=(m,hi) if neck(o)>=0 else (lo,m)
        rel[N[i]+("+" if sg>0 else "-")]=round((lo+hi)/2,2)
    res["let_go_within_mm_of_home"]=rel; print(rel,flush=True)
    res["all_four_off_same_amount_room_mm"]={e:round(float(min(neck([e*a for a in q]) for q in itertools.product((1,-1),repeat=4) if q[0]==1)),3) for e in (.1,.2,.3)}
    print(res["all_four_off_same_amount_room_mm"],flush=True)
    json.dump(res,open(H+"/out/marble.json","w"),indent=1)
