"""Copy of attack/a3b_walls3d.py for version 2: held only where the guide rib runs, not at the spring arm.
Attack 3b: the worst wall pushes again on the real 3-D plate (rings, and footbridges if any): voxel FE, 8-node bricks with bending modes.
a3b_walls3d.py build_dir loads_from [count]"""
import os; os.environ["OMP_NUM_THREADS"]="1"
import json,sys,numpy as np,trimesh,scipy.sparse as sp,time
from scipy.sparse.linalg import splu
from scipy.ndimage import label
from shapely import contains_xy
from shapely.geometry import Polygon
from manifold3d import Manifold,Mesh
b,src,cnt=sys.argv[1],sys.argv[2],int(sys.argv[3]); m=json.load(open(f"walls/{src}/model.json")); d=m["dims"]; top=json.load(open(f"walls/{src}/top_loads.json"))
E0,nu=2400.,.35; h=float(os.environ.get("VOX",.7)); q=h/2; la=E0*nu/(1+nu)/(1-2*nu); G=E0/2/(1+nu); D=np.diag([2*G]*3+[G]*3); D[:3,:3]+=la
xi=np.array([[x,y,z] for z in(-1,1) for x,y in((-1,-1),(1,-1),(1,1),(-1,1))])
def strain(g): # grads (k,3)->B
    B=np.zeros((6,3*len(g)))
    for i,(x,y,z) in enumerate(g): B[:,3*i:3*i+3]=[[x,0,0],[0,y,0],[0,0,z],[y,x,0],[0,z,y],[z,0,x]]
    return B
K=np.zeros((24,24));Ku=np.zeros((24,9));Ka=np.zeros((9,9))
def bs(s):
    g=np.array([[xi[i,a]*np.prod([1+xi[i,c]*s[c] for c in range(3) if c!=a])/8/q for a in range(3)] for i in range(8)]); return strain(g),strain(np.diag(-2*np.array(s)/q))
for s in np.array(np.meshgrid(*[[-1/3**.5,1/3**.5]]*3)).reshape(3,-1).T: B,A=bs(s); K+=B.T@D@B*q**3;Ku+=B.T@D@A*q**3;Ka+=A.T@D@A*q**3
K8=K-Ku@np.linalg.solve(Ka,Ku.T); S0=D@bs([0,0,0])[0]
R=[]
for pl in ("h0","h1"):
    L=[t for t in top if t["plate"]==pl][:cnt]
    if not L: continue
    M=trimesh.load(f"walls/{b}/{pl}.stl"); M.merge_vertices(); MM=Manifold(Mesh(np.asarray(M.vertices,np.float32),np.asarray(M.faces,np.uint32))); assert MM.volume()>100; sg=1 if pl=="h0" else -1; ylim=sorted((sg*.9,sg*(d["yEdge"]+.1)))
    xs=np.arange(M.bounds[0,0]+q,M.bounds[1,0],h); ys=np.arange(ylim[0]+q,ylim[1],h); zs=np.arange(d["zh"]+q,d["zh"]+d["hT"]+3.2,h); X,Y=np.meshgrid(xs,ys,indexing="ij"); on=np.zeros((len(xs),len(ys),len(zs)),bool)
    for k,z in enumerate(zs):
        ps=sorted((Polygon(p) for p in MM.slice(z).to_polygons()),key=lambda p:-p.area); g=None
        for p in ps: g=p if g is None else (g.difference(p) if g.contains(p.representative_point()) else g.union(p))
        if g is not None: on[:,:,k]=contains_xy(g,X,Y)
    lb,_=label(on); on=lb==np.argmax(np.bincount(lb.ravel())[1:])+1; e=np.argwhere(on); ny,nz=len(ys)+1,len(zs)+1; nid=lambda a,b,c:(a*ny+b)*nz+c
    of=((xi+1)/2).astype(int); con=np.stack([nid(*(e+o).T) for o in of],1); u,inv=np.unique(con,return_inverse=True); con=inv.reshape(con.shape); dof=(con[:,:,None]*3+np.arange(3)).reshape(len(e),24); nd=3*len(u)
    XY=np.stack([xs[0]-q+(u//nz//ny)*h,ys[0]-q+(u//nz%ny)*h,zs[0]-q+(u%nz)*h],1); ar=d["armSpan"][pl]; held=(np.abs(XY[:,1])>d["held"])&~((XY[:,0]>ar[0])&(XY[:,0]<ar[1])); fr=np.repeat(~held,3)
    Kg=sp.csr_matrix((np.tile(K8.ravel(),len(e)),(np.repeat(dof,24,1).ravel(),np.tile(dof,(1,24)).ravel())),shape=(nd,nd)).tocsr()[fr][:,fr]; t0=time.time(); lu=splu(Kg.tocsc(),permc_spec="MMD_AT_PLUS_A",options=dict(SymmetricMode=True,DiagPivotThresh=0.0)); print("  dof",Kg.shape[0],"factor s %.0f"%(time.time()-t0),flush=True); cen=np.stack([xs[e[:,0]],ys[e[:,1]],zs[e[:,2]]],1)
    for t in L:
        C=np.array(t["C"]);v=np.array(t["u"]); rp=d["pinD"]/2; r=np.hypot(*(XY[:,:2]-C).T); w=(r<rp+.5)&(XY[:,2]<=d["zh"]+d["hT"]+.01)&((XY[:,:2]-C)@v>0); f=((XY[w,:2]-C)@v); F=np.zeros(nd); F[np.nonzero(w)[0]*3]=v[0]*f/f.sum(); F[np.nonzero(w)[0]*3+1]=v[1]*f/f.sum()
        x=lu.solve(F[fr]);info=float(np.abs(Kg@x-F[fr]).max()); U=np.zeros(nd);U[fr]=x; s=(S0@U[dof].T).T
        T=np.zeros((len(s),3,3)); T[:,0,0],T[:,1,1],T[:,2,2]=s[:,0],s[:,1],s[:,2]; T[:,0,1]=T[:,1,0]=s[:,3]; T[:,1,2]=T[:,2,1]=s[:,4]; T[:,0,2]=T[:,2,0]=s[:,5]
        p1=np.linalg.eigvalsh(T)[:,2]; ok=(np.hypot(*(cen[:,:2]-C).T)>rp+1.2)&(cen[:,2]<d["zh"]+d["hT"]); W=(d["pitch"]-2*d["slotR"]); k=np.argmax(np.where(ok,p1,0)); q99=np.sort(p1[ok])[-8]*W/(W-h); dfl=F@U
        rest=(cen[:,2]>d["zh"]+d["hT"])&(np.hypot(*(cen[:,:2]-C).T)>rp); tie=p1[rest].max() if rest.any() else 0
        R.append((45/q99,dfl,45/tie if tie else 1e9,f"{pl} {t['push']}{t['dr']:+d} from {t['state']} pin at {t['C']}"))
        if cnt<=4: print(f"{b} {pl} {t['push']}{t['dr']:+d} from {t['state']} pin at {t['C']}: break {45/q99:.1f} N, {dfl*20:.2f} mm at 20 N (2-D said {t['brk2d']:.1f} N, {t['defl2d']*20:.2f} mm); stress in ring/bridge {tie*20:.0f} MPa at 20 N; residual {info:.0e}",flush=True)
R.sort(); w=np.array([r[0] for r in R]); k=np.array([r[2] for r in R]); df=np.array([r[1] for r in R])
print(f"{b}: 3-D, {len(R)} distinct blocked contacts (weakest first from 2-D). wall breaks (45 MPa) below 20 N: {(w<20).sum()}, below 30 N: {(w<30).sum()}; weakest wall {w[0]:.1f} N; deflection at 20 N max {df.max()*20:.2f} mm; ring or bridge over 45 MPa below 20 N: {(k<20).sum()}, weakest {k.min():.0f} N")
for r in R[:4]: print("   wall breaks %.1f N, %.2f mm at 20 N, ring/bridge %.0f N: %s"%(r[0],r[1]*20,r[2],r[3]))
