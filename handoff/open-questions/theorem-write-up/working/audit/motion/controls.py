"""Controls for lean_cheat.py and the planar facts used for rods that roll."""
import sys,io,contextlib,math,numpy as np
sys.argv=["x","4","0.05","0.002"]
src=open("/root/out/audit/motion/lean_cheat.py").read().split("worst={}; prev=None")[0]
with contextlib.redirect_stdout(io.StringIO()): exec(src)
def legal(tp,tq,d,ee_):
    global ee
    ee=ee_
    PB=[boxes(maxplate(p)) for p in plates]; RB=[boxes(maxboxes(r)) for r in rods]
    parts=[(put(PB[0],I,np.array([0,tp,0.])),I),(put(PB[1],I,np.array([0,tq,0.])),I)]+[(put(RB[r],I,np.array([d[r][0],0,d[r][1]],float)),I) for r in range(M)]
    w=max(depth(B,R,(WC,WH),I) for B,R in parts)
    for (B,R),(C,S) in itertools.combinations(parts,2): w=max(w,depth(B,R,C,S))
    return w<=1e-9
pl=[(0,0),(1,0),(0,1),(1,1)]
print("whole size, which (p,q) have a full arrangement:",[(p,q) for p in(0,1) for q in(0,1) if any(legal(p,q,[a,(0,0),(0,0),b],0) for a in pl for b in pl)])
# flat p (no lean), trimmed: q moves half way -> must be illegal for all rod places tried, p anywhere on a grid
bad=[(tp,a,b) for tp in np.linspace(0,1,41) for a in [(x,z) for x in np.linspace(-.05,1.05,12) for z in np.linspace(-.05,1.05,12)][::1] for b in [a] if False]
ok=False
G=[(x,z) for x in np.linspace(-.05,1.05,23) for z in np.linspace(-.05,1.05,23)]
ee=0.05
PB=[boxes(maxplate(p)) for p in plates]; RB=[boxes(maxboxes(r)) for r in rods]
def free(r,tp,tq,g):
    B=put(RB[r],I,np.array([g[0],0,g[1]])); 
    return depth(B,I,(WC,WH),I)<=1e-9 and depth(B,I,put(PB[0],I,np.array([0,tp,0.])),I)<=1e-9 and depth(B,I,put(PB[1],I,np.array([0,tq,0.])),I)<=1e-9
res=[]
for tp in np.linspace(0,1,21):
    res.append((round(tp,2),any(free(0,tp,.5,g) for g in G),any(free(3,tp,.5,g) for g in G)))
print("flat p, q half way, trim .05: heights tp where rod 0 / rod 3 fit:",[t for t,a,b in res if a],[t for t,a,b in res if b],"both:",[t for t,a,b in res if a and b])
