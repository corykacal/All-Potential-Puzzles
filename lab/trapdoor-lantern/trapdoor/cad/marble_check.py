"""Independent marble and contact checks from manifest dims only (numpy/scipy/shapely/trimesh).
Opening = region free of plate seen from above. 'Held' means no disc of the marble's radius fits."""
import json, sys, itertools, glob, os
import numpy as np
from scipy.ndimage import distance_transform_edt as edt, label, binary_dilation
from shapely.geometry import LineString, Point
from shapely.ops import unary_union
import trimesh
here=os.path.dirname(os.path.abspath(__file__)); m=json.load(open(here+"/out/manifest.json")); d=m["dims"]; L=m["layout"]
R,rb,g,p,n=d["holeR"],d["ballD"]/2,d["seamHalf"],d["pitch"],L["n"]; res={}
h=.1; ax=np.arange(-26,26+h/2,h); X,Y=np.meshgrid(ax,ax,indexing="ij"); err=h*.75
well=X**2+Y**2<=d["wellR"]**2
def deck(a,b,lower,r0=R,r1=None):
    """Open area of one deck. a,b: displacement in mm of each plate from home."""
    r1=r0 if r1 is None else r1
    if not lower: U,V,S=X,Y,1
    else: U,V,S=Y,X,-1     # v0 is west (x<0), v1 east; h0 north (y>0), h1 south
    first=V>0 if not lower else V<0
    o=np.abs(V)<g
    o|=np.where(first,(U-a)**2+V**2<=r0*r0,(U-b)**2+V**2<=r1*r1)
    return o
# 1. flat disc-fit, all 9^4 whole and half stops relative to this home
def offs(k): return [(i/2-L["home"][k])*p for i in range(2*n-1)]
up={(a,b):deck(a,b,0) for a in offs(0) for b in offs(1)}
lo={(a,b):deck(-a,-b,1) for a in offs(2) for b in offs(3)}
best={}; cnt=0
cen=slice(len(ax)//2-120,len(ax)//2+121)
W=well[cen,cen]; U={k:v[cen,cen]&W for k,v in up.items()}; D={k:v[cen,cen] for k,v in lo.items()}
worst=0; full=0; homeR=0
for ku,u in U.items():
    for kl,l in D.items():
        r=edt(u&l,sampling=h).max(); cnt+=1
        if not any(ku+kl): homeR=r; continue
        worst=max(worst,r)
        if not any(abs(x)%p>1e-6 for x in ku+kl): full=max(full,r)
res["states_2d"]=cnt; res["home_max_disc_r"]=round(homeR,2); res["worst_halfstop_disc_r"]=round(worst+err,2); res["worst_fullstop_disc_r"]=round(full+err,2); res["marble_r"]=rb
# 2. one plate (or an equal pair) creeping off home: release window and sink depth
def fit(u,l): return edt(u&l&well,sampling=h).max()
def sink(r): return rb if r>=rb else rb-np.sqrt(rb*rb-r*r)
rows=[]
for e in np.arange(0,8.01,.25):
    a=fit(deck(e,0,0),deck(0,0,1)); b=fit(deck(e,e,0),deck(0,0,1)); c=fit(deck(e,-e,0),deck(0,0,1))
    rows.append((float(e),round(float(a),2),round(float(b),2),round(float(c),2),round(float(sink(a)),2)))
res["creep e|one plate r|pair same r|pair opposed r|sink one"]=[r for r in rows if r[0]%1==0 or r[0]<3]
# 3. full 3D: can the marble centre find any way down, with the bevelled lips and deck gap? (flood fill)
def pass3(hu,lu,rb=rb,step=.3):
    a=np.arange(-9,9.01,step); Nx=len(a); A,B=np.meshgrid(a,a,indexing="ij")
    zs=np.arange(-rb-1,d["vT"]+d["vGap"]+d["hT"]+rb+.6,step)
    solids=[]; cols=slice(None)
    lay=[]
    for z in np.arange(.1,d["vT"]+d["vGap"]+d["hT"],.3):
        up_=z>d["vT"]+d["vGap"]
        if d["vT"]<z<d["vT"]+d["vGap"]: continue
        zz=z-(d["vT"]+d["vGap"] if up_ else 0); rr=R+max(0,zz-d["lip"])
        o=deck(*hu,0,rr) if up_ else deck(*lu,1,rr)
        lay.append((z,edt(o,sampling=h)))
    idx=np.round((a+26)/h).astype(int); free=np.zeros((Nx,Nx,len(zs)),bool)
    for k,z in enumerate(zs):
        f=np.ones((Nx,Nx),bool) if z<-rb else A**2+B**2<=(d["wellR"]-rb+.01)**2 if z>d["vT"]+d["vGap"]+d["hT"] else A**2+B**2<=81
        for zl,D_ in lay:
            q=rb*rb-(z-zl)**2
            if q>0: f&=D_[np.ix_(idx,idx)]>=np.sqrt(q)-.07
        free[:,:,k]=f
    lab,_=label(free,np.ones((3,3,3))); c=Nx//2
    top=lab[c,c,-1]; kk=np.where((lab==top).any((0,1)))[0]
    return top>0 and kk[0]<2, round(float(zs[kk[0]]-(d["vT"]+d["vGap"]+d["hT"])),2)
res["3d_home_falls"]=bool(pass3((0,0),(0,0))[0])
half=p/2; ok=[]; low=9
for q in itertools.product((-p,-half,0,half,p),repeat=4):
    if not any(q): continue
    if sum(1 for x in q if x)>2 and not all(abs(x) in(0,half) for x in q): continue
    f,z=pass3(q[:2],q[2:]); ok.append(f); low=min(low,z)
res["3d_offhome_tested"]=len(ok); res["3d_offhome_falls"]=int(sum(ok)); res["3d_lowest_centre_above_deck_top"]=low
for D0 in (15,15.5,16.5): res[f"3d_marble_{D0}"]={"home":bool(pass3((0,0),(0,0),D0/2)[0]),"half_stops_leak":int(sum(pass3(q[:2],q[2:],D0/2)[0] for q in itertools.product((-half,0,half),repeat=4) if any(q)))}
e3=[e for e in np.arange(.25,4.1,.25) if pass3((e,0),(0,0))[0]]; res["3d_releases_with_one_h_plate_off_by_up_to_mm"]=float(max(e3)) if e3 else 0
# 4. contact width: pin-centre free space stays inside a thin tube round the open edges
rp=d["pinD"]/2; tube=[]
for k,M in L["mazes"].items():
    net=unary_union([LineString([(a[0]*p,a[1]*p),(b[0]*p,b[1]*p)]) for a,b in M["edges"]])
    slot=net.buffer(d["slotR"],64).buffer(d["soften"],32).buffer(-d["soften"],32); free=slot.buffer(-rp,32)
    pts=[q for G in getattr(free,"geoms",[free]) for q in [*G.exterior.coords,*[c for I in G.interiors for c in I.coords]]]
    tube.append(max(net.distance(Point(q)) for q in pts))
t=max(tube); res["pin_centre_max_stray_mm"]=round(t,3); res["alpha_effective"]=round(1-t/p,3); res["alpha_worst_0.3mm_undersize_pin_and_0.3_oversize_slot"]=round(1-(t+.3)/p,3)
yh=2*d["guide"]/(2*d["hx"]); yv=2*d["guide"]/(2*d["vy"])
res["yaw_stray_at_pin_mm"]={"h":round(yh*d["Ax"]/1,3),"v":round(yv*d["Ay"]/1,3)}; res["pin_clear_per_side"]=d["pinClear"]
# 5. STL health
for f in sorted(glob.glob(here+"/out/*.stl")):
    q=trimesh.load(f); e=q.bounding_box.extents
    res.setdefault("stl",{})[os.path.basename(f)]={"watertight":bool(q.is_watertight and q.is_winding_consistent),"bodies":int(q.body_count),"bed":bool(max(e[:2])<220),"mm":[round(float(x),1) for x in e]}
print(json.dumps(res,indent=None).replace('], ["','],\n ["').replace(', "',',\n "'))
