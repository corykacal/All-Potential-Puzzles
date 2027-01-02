"""Attack 2: marble freed early, pinched or jammed. Uses the assembled STLs near the well (surface points every ~0.3 mm).
Inside the well the marble centre can only move +-(wellR-ballR), so its lowest position is a height field."""
import json,sys,numpy as np,trimesh,itertools
from scipy.optimize import linprog
name=sys.argv[1]; m=json.load(open(f"build_{name}/model.json")); d=m["dims"]; L=m["layout"]; n=L["n"]; P=d["pitch"]; home=L["home"]
R=float(sys.argv[2])/2 if len(sys.argv)>2 else d["ballD"]/2
K=["h0","h1","v0","v1"]; top=d["zh"]+d["hT"]
def pts(k):
    q=trimesh.load(f"build_{name}/{k}.stl"); r=12.5 if k=="well" else 26
    for ax in (0,1):
        for s in (1,-1):
            nn=np.zeros(3);nn[ax]=-s; o=np.zeros(3);o[ax]=s*r*(1 if k=="well" or True else 1); 
            lim=36 if (k[0]=="h" and ax==0) or (k[0]=="v" and ax==1) else 12.5
            o[ax]=s*lim; q=trimesh.intersections.slice_mesh_plane(q,nn,o)
    v,f=trimesh.remesh.subdivide_to_size(q.vertices,q.faces,.3,max_iter=14); return np.unique(np.round(v,3),axis=0)
V={k:pts(k) for k in K+["well"]}
g=np.arange(-.9,.91,.06); X,Y=np.meshgrid(g,g,indexing="ij"); ok=np.hypot(X,Y)<=d["wellR"]-R+1e-9; C=np.stack([X[ok],Y[ok]],1)
off=np.arange(-8,8.01,.5)   # displacement from home in the plate's own direction (world +x for h, south for v)
def height(p):
    z=np.full(len(C),-99.)
    p=p[(np.hypot(p[:,0],p[:,1])<R+1.3)]
    for i in range(0,len(p),4000):
        q=p[i:i+4000]; r2=((C[:,None]-q[None,:,:2])**2).sum(2); z=np.maximum(z,np.where(r2<R*R,q[None,:,2]+np.sqrt(np.maximum(0,R*R-r2)),-99).max(1))
    return z
def place(k,e,lat=0,s=None):
    i=K.index(k); w=(home[i]*P-d["half"]+e); return V[k]+np.array([w,lat,0] if k[0]=="h" else [lat,-w,0])
cache={}
def H(k,e,lat=0):
    q=(k,round(e,3),lat)
    if q not in cache: cache[q]=height(place(k,e,lat))
    return cache[q]
fall=d["zh"]-3   # centre this low = through the h deck and sinking past the v deck
out={"h0":(0,1),"h1":(0,-1),"v0":(-1,0),"v1":(1,0)}
# a. every combination within one pitch of home: does it fall?
def scan(latsign):
    A=[]
    for k in K:
        l=latsign*.3*(1 if k in("h0","v1") else -1); A.append(np.stack([H(k,e,l) for e in off]))
    n_=len(off); hh=np.maximum(A[0][:,None],A[1][None]).reshape(-1,len(C)); vv=np.maximum(A[2][:,None],A[3][None]).reshape(-1,len(C)); far=0;cnt=0;single={k:0 for k in K}
    for i in range(len(hh)):
        z=np.maximum(hh[i],vv).min(1); f=np.nonzero(z<fall)[0]
        for j in f:
            o=[off[i//n_],off[i%n_],off[j//n_],off[j%n_]]; cnt+=1; far=max(far,max(map(abs,o)))
            nz=[x for x in range(4) if o[x]]
            if len(nz)==1: single[K[nz[0]]]=max(single[K[nz[0]]],abs(o[nz[0]]))
    return cnt,far,single
print(name,"marble",2*R)
for t,s in (("plates nominal",0),("plates shifted outward 0.3",1),("plates shifted inward 0.3",-1)):
    c,f,si=scan(s); print(f" {t}: falls in {c} of {len(off)**4} offsets, farthest any plate is from home {f} mm (a click is {P}); one plate off by up to {si}; falls at exact home: {bool(np.max([H(k,0,s*.3*(1 if k in('h0','v1') else -1)) for k in K],axis=0).min()<fall)}")
# b/c. walk every reachable legal move in 0.5 mm steps
edges={k:{frozenset((tuple(a),tuple(b))) for a,b in M["edges"]} for k,M in L["mazes"].items()}; N=n-1
def legal(s,a,t):
    for o in (0,1):
        i,j=(a,o) if a<2 else (o,a-2)
        if frozenset(((N-s[i],s[2+j]),(N-t[i],t[2+j]))) not in edges[f"h{i}v{j}"]: return False
    return True
far_=lambda e:max(-24.,min(24.,e))
def rest(e):
    z=np.max([H(k,x) for k,x in zip(K,e)],axis=0); i=np.argmin(z); return np.array([*C[i],z[i]]),z[i]
def jam(c,e,a,dr):
    """least friction at which pushing plate a along dr is carried by the marble (force closure), or None"""
    u=np.array([dr,0,0]) if a<2 else np.array([0,-dr,0]); con=[]
    for k,x in list(zip(K,e))+[("well",0)]:
        q=V["well"] if k=="well" else place(k,x); r=c-q; D=np.linalg.norm(r,axis=1); w=D<R+.07
        if not w.any(): continue
        N_=r[w]/D[w][:,None]; keep=[]
        for v in N_[np.argsort(D[w])]:
            if all(v@y<.985 for y in keep): keep.append(v)
        con+= [(k,v) for v in keep[:12]]
    if not any(k==K[a] and v@u>1e-3 for k,v in con): return None
    def feas(mu):
        G=[];B=[]
        for k,v in con:
            t1=np.cross(v,[0,0,1.]); t1=t1 if np.linalg.norm(t1)>1e-3 else np.array([1.,0,0]); t1/=np.linalg.norm(t1); t2=np.cross(v,t1)
            for h in range(12):
                f=v+mu*(np.cos(h*np.pi/6)*t1+np.sin(h*np.pi/6)*t2); G.append(np.r_[f,np.cross(-R*v,f)]); B.append(f@u if k==K[a] else 0)
        G=np.array(G).T; r=linprog(np.zeros(G.shape[1]),A_eq=np.vstack([G,B]),b_eq=np.r_[np.zeros(6),1],method="highs"); return r.status==0
    if not feas(1.0): return 9.
    lo,hi=0,1.
    for _ in range(7):
        md=(lo+hi)/2
        if feas(md): hi=md
        else: lo=md
    return hi
res={}; deep={}
# start from every reachable state and legal step; marble resting
for s in map(tuple,m["reach"]):
    e0=[(s[i]-home[i])*P for i in range(4)]; c,z=rest(e0); deep[s]=top+R-z
    for a in range(4):
        for dr in (-1,1):
            t=list(s);t[a]+=dr
            if not 0<=t[a]<n or not legal(s,a,t): continue
            if list(s)==list(home): continue
            for q in np.arange(0,8,.5):
                e=list(e0); e[a]+=dr*q; key=(tuple(e),a,dr)
                if key in res: continue
                c,z=rest(e)
                if z<fall: res[key]=("falls",z); continue
                j=jam(c,e,a,dr); res[key]=(j,top+R-z)
dv=np.array(list(deep.values())); hs=[s for s in deep if list(s)!=list(home)]
w=max(hs,key=lambda s:deep[s]); print(f" marble sunk below the closed level at reachable stops: >1 mm in {sum(deep[s]>1 for s in hs)} of {len(hs)}, deepest {deep[w]:.2f} mm at {w}")
J=[(v[0],v[1],k) for k,v in res.items() if v[0] not in (None,"falls")]; J.sort(key=lambda r:r[0])
for mu in (.2,.25,.3,.35,.4,.5): 
    b=[r for r in J if r[0]<=mu]; print(f" friction {mu}: marble locks a pushed plate at {len(b)} of {len(res)} sampled positions")
for r in J[:6]: print("  locks at mu>=%.2f sunk %.2f mm; offsets from home %s, pushing %s%+d"%(r[0],r[1],[float(x) for x in r[2][0]],K[r[2][1]],r[2][2]))
print(" falls during",len({(k[1],k[2]) for k,v in res.items() if v[0]=='falls'}),"kinds of move; max offset when it falls",max([max(map(abs,k[0])) for k,v in res.items() if v[0]=='falls'] or [0]))
