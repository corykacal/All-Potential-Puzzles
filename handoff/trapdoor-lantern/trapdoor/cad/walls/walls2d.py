"""Copy of attack/a3_walls.py for version 2: held only where the guide rib runs, not at the spring arm.
Attack 3: push a blocked move. 2-D plane-stress FE of each h plate (real slice of the solid, 4 mm thick),
guides held, pin load on the wall it really meets. For each reachable blocked move: wall deflection and peak stress per N.
One pin takes the whole push unless both are blocked (then half each)."""
import json,sys,numpy as np,scipy.sparse as sp
from scipy.sparse.linalg import splu
from shapely.geometry import Polygon,Point
from shapely import contains_xy
from shapely.ops import unary_union
sys.argv+=["4","2.2"][len(sys.argv)-2:] if len(sys.argv)<4 else []
name=sys.argv[1]; m=json.load(open(f"walls/{name}/model.json")); d=m["dims"]; L=m["layout"]; n=L["n"]; P=d["pitch"]; N=n-1
E0,nu=2400.,.35; h=.4; T=d["hT"]; rp=d["pinD"]/2
def poly(ps):
    out=None
    for p in sorted((Polygon(q) for q in ps),key=lambda p:-p.area):
        out=p if out is None else (out.difference(p) if out.contains(p.representative_point()) else out.union(p))
    return out
WS=(P-2*d["slotR"])/(P-2*d["slotR"]-h)   # bending stress at the wall surface / at the outer element centre
D=E0/(1-nu**2)*np.array([[1,nu,0],[nu,1,0],[0,0,(1-nu)/2]])
# 4-node quad with incompatible bending modes (Wilson Q6), so 5 elements across a wall bend correctly
def quad():
    K=np.zeros((8,8));Kua=np.zeros((8,4));Kaa=np.zeros((4,4)); q=h/2; G=1/3**.5; xi=np.array([-1,1,1,-1]);et=np.array([-1,-1,1,1])
    def B(s,t):
        dx=xi*(1+et*t)/4/q; dy=et*(1+xi*s)/4/q; b=np.zeros((3,8)); b[0,0::2]=dx;b[1,1::2]=dy;b[2,0::2]=dy;b[2,1::2]=dx
        a=np.zeros((3,4)); a[0,0]=-2*s/q;a[2,1]=-2*s/q;a[2,2]=-2*t/q;a[1,3]=-2*t/q; return b,a
    for s in(-G,G):
        for t in(-G,G):
            b,a=B(s,t);w=q*q*T;K+=b.T@D@b*w;Kua+=b.T@D@a*w;Kaa+=a.T@D@a*w
    R=np.linalg.solve(Kaa,Kua.T); S=[]
    for s in(-.58,.58):
        for t in(-.58,.58): b,a=B(s,t); S.append(D@(b-a@R))
    return K-Kua@R,np.array(S)
K8,S8=quad()
edges={k:{frozenset((tuple(a),tuple(b))) for a,b in M["edges"]} for k,M in L["mazes"].items()}
rows=[]
for i in (0,1):
    pl=poly(m["plans"][f"h{i}"]); x0,y0,x1,y1=pl.bounds; nx=int(round((x1-x0)/h)); ny=int(round((y1-y0)/h))
    cx=x0+(np.arange(nx)+.5)*h; cy=y0+(np.arange(ny)+.5)*h; X,Y=np.meshgrid(cx,cy,indexing="ij"); on=contains_xy(pl,X,Y)
    from scipy.ndimage import label
    lb,c=label(on); on=lb==np.argmax(np.bincount(lb.ravel())[1:])+1
    nid=lambda a,b:a*(ny+1)+b; e=np.argwhere(on); con=np.stack([nid(e[:,0],e[:,1]),nid(e[:,0]+1,e[:,1]),nid(e[:,0]+1,e[:,1]+1),nid(e[:,0],e[:,1]+1)],1)
    dof=np.stack([2*con,2*con+1],2).reshape(len(e),8); nd=2*(nx+1)*(ny+1)
    K=sp.csr_matrix((np.tile(K8.ravel(),len(e)),(np.repeat(dof,8,1).ravel(),np.tile(dof,(1,8)).ravel())),shape=(nd,nd))
    used=np.unique(dof); nodes=np.array([(x0+a*h,y0+b*h) for a in range(nx+1) for b in range(ny+1)])
    # held at outer rail side (knob strip), which is solid: y beyond the maze window
    q_=nodes[used//2]; ar=d["armSpan"][f"h{i}"]; far=np.where((np.abs(q_[:,1])>d["held"])&~((q_[:,0]>ar[0])&(q_[:,0]<ar[1])))[0]; free=np.setdiff1d(used,used[far]); lu=splu(K[free][:,free].tocsc())
    emap=-np.ones((nx,ny),int); emap[on]=np.arange(len(e))
    cache={}
    def load(px,py,ux,uy):
        """pin centre px,py (plate frame) is pressed along u onto the wall: find contact, load nodes in a +-1 mm patch"""
        key=(round(px,2),round(py,2),ux,uy)
        if key in cache: return cache[key]
        s=np.arange(0,7,.02); mi=1e9
        circ=[pl.intersection(Point(px+ux*a,py+uy*a).buffer(rp)).area>1e-3 for a in s]; a=s[np.argmax(circ)]
        C=np.array([px+ux*a,py+uy*a]); nn=nodes[used[::2]//2]; r=np.hypot(*(nn-C).T); w=r<rp+.45
        q=nn[w]; f=np.maximum(0,((q-C)@[ux,uy])/rp); F=np.zeros(nd); ids=used[::2][w]
        F[ids]=ux*f/f.sum(); F[ids+1]=uy*f/f.sum(); U=np.zeros(nd); U[free]=lu.solve(F[free])
        defl=F@U; sg=np.einsum("gij,ej->egi",S8,U[dof]); # principal tension
        sx,sy,t=sg[...,0],sg[...,1],sg[...,2]; p1=(sx+sy)/2+np.hypot((sx-sy)/2,t); vm=np.sqrt(sx**2-sx*sy+sy**2+3*t*t)
        cen=np.stack([x0+(e[:,0]+.5)*h,y0+(e[:,1]+.5)*h],1); ok=np.hypot(*(cen-C).T)>rp+1.2
        j=np.argmax(np.where(ok,p1.mean(1),0)); cache[key]=(defl,p1.mean(1)[j]*WS,cen[j],a,C); return cache[key]
    for s in m["reach"]:
        def pin(j): return ((1 if j else -1)*d["Ax"]+(n-1-s[i])*P-d["half"], (1 if i==0 else -1)*d["Ay"]-(s[2+j]*P-d["half"]))
        cell=lambda q,j:(N-q[i],q[2+j])
        for a in (i,2,3):
            for dr in (-1,1):
                t=list(s); t[a]+=dr
                if not 0<=t[a]<n: continue
                js=(0,1) if a<2 else (a-2,)
                blk=[j for j in js if frozenset((cell(s,j),cell(t,j))) not in edges[f"h{i}v{j}"]]
                # v plate: may be blocked by the other h plate as well; count only this one
                if a>=2:
                    o=1-i; co=lambda q:(N-q[o],q[2+a-2]); 
                    if frozenset((co(s),co(t))) not in edges[f"h{o}v{a-2}"] and blk: blk=blk+["other"]
                for j in blk:
                    if j=="other": continue
                    u=(-dr,0) if a==i else (0,-dr)   # pin motion relative to plate
                    df,sg,wh,gap,C=load(*pin(j),*u); rows.append((sg/len(blk),df/len(blk),len(blk),f"h{i}",j,tuple(s),"h0 h1 v0 v1".split()[a],dr,tuple(np.round(wh,1)),round(gap,2),tuple(np.round(C,1))))
rows.sort(key=lambda r:-r[0]); S=np.array([r[0] for r in rows]); W=np.array([r[1] for r in rows])
print(f"{name}: {len(rows)} blocked pushes at reachable states")
for F in (10,20,30): print(f" push {F} N: peak in-plane stress >45 MPa (breaks) in {np.mean(S*F>45):.0%} of blocked pushes; wall deflects >1 mm in {np.mean(W*F>1):.0%}, >3 mm in {np.mean(W*F>3):.0%}")
print(" force to 45 MPa: worst %.1f N, median %.1f N; stiffness worst %.1f N/mm, median %.1f"%(45/S[0],45/np.median(S),1/W.max(),1/np.median(W)))
seen=set()
for r in rows:
    k=(r[3],r[10]); 
    if k in seen: continue
    seen.add(k)
    if len(seen)>8: break
    print("  break %.1f N, %.2f mm at 20 N, plate %s pin v%d state %s push %s%+d, root near %s, contact %s, blocking pins %d"%(45/r[0],r[1]*20,r[3],r[4],r[5],r[6],r[7],r[8],r[10],r[2]))
top=[];seen=set()
for r in rows:
    k=(r[3],r[10])
    if r[2]>1 or k in seen: continue
    seen.add(k); a="h0 h1 v0 v1".split().index(r[6]); top.append(dict(plate=r[3],C=[float(x) for x in r[10]],u=[-r[7],0] if a<2 else [0,-r[7]],state=[int(x) for x in r[5]],push=r[6],dr=int(r[7]),brk2d=45/r[0],defl2d=r[1]))
json.dump(top,open(f"walls/{name}/top_loads.json","w"))
