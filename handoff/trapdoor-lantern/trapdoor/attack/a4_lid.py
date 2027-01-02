"""Attack 4: pull a handle up. Thin-plate bending FE (ACM rectangle) of the real lid slice, held only at the four corner keys.
Load: the h plate's rim presses up under the lid along its rail slot. Well flange and seam rib stiffening ignored."""
import json,sys,numpy as np,scipy.sparse as sp
from scipy.sparse.linalg import splu
from scipy.ndimage import label
from shapely.geometry import Polygon
from shapely import contains_xy
name=sys.argv[1]; m=json.load(open(f"build_{name}/model.json")); d=m["dims"]; h=1.0; E,nu=2400.,.35; T=float(sys.argv[2]) if len(sys.argv)>2 else d["lidT"]
pl=None
for p in sorted((Polygon(q) for q in m["plans"]["lid"]),key=lambda p:-p.area): pl=p if pl is None else (pl.difference(p) if pl.contains(p.representative_point()) else pl.union(p))
B=d["body"]; c=np.arange(-B+h/2,B,h); n=len(c); X,Y=np.meshgrid(c,c,indexing="ij"); on=contains_xy(pl,X,Y); lb,_=label(on); on=lb==np.argmax(np.bincount(lb.ravel())[1:])+1
# ACM element: w = poly of 12 terms, dofs w, w_y, -w_x
P=lambda x,y:np.array([1,x,y,x*x,x*y,y*y,x**3,x*x*y,x*y*y,y**3,x**3*y,x*y**3])
Py=lambda x,y:np.array([0,0,1,0,x,2*y,0,x*x,2*x*y,3*y*y,x**3,3*x*y*y]); Px=lambda x,y:np.array([0,1,0,2*x,y,0,3*x*x,2*x*y,y*y,0,3*x*x*y,y**3])
k2=lambda x,y:np.array([[0,0,0,2,0,0,6*x,2*y,0,0,6*x*y,0],[0,0,0,0,0,2,0,0,2*x,6*y,0,6*x*y],[0,0,0,0,2,0,0,4*x,4*y,0,6*x*x,6*y*y]])
q=h/2; A=np.array([f(x,y) for x,y in((-q,-q),(q,-q),(q,q),(-q,q)) for f in(P,Py,lambda x,y:-Px(x,y))]); Ai=np.linalg.inv(A)
D=E*T**3/12/(1-nu**2)*np.array([[1,nu,0],[nu,1,0],[0,0,(1-nu)/2]]); g,w=np.polynomial.legendre.leggauss(3); K=sum(w[i]*w[j]*q*q*(k2(q*g[i],q*g[j])@Ai).T@D@(k2(q*g[i],q*g[j])@Ai) for i in range(3) for j in range(3))
e=np.argwhere(on); N=n+1; nid=lambda a,b:a*N+b; con=np.stack([nid(e[:,0],e[:,1]),nid(e[:,0]+1,e[:,1]),nid(e[:,0]+1,e[:,1]+1),nid(e[:,0],e[:,1]+1)],1); dof=(con[:,:,None]*3+np.arange(3)).reshape(len(e),12); nd=3*N*N
Kg=sp.csr_matrix((np.tile(K.ravel(),len(e)),(np.repeat(dof,12,1).ravel(),np.tile(dof,(1,12)).ravel())),shape=(nd,nd)); used=np.unique(dof); nx=-B+np.arange(N)*h; XY=np.array([(a,b) for a in nx for b in nx]); un=np.unique(con)
key=un[(np.hypot(np.abs(XY[un,0])-d["key"],np.abs(XY[un,1])-d["key"])<7.6)]; fix=np.concatenate([3*key]); free=np.setdiff1d(used,fix); lu=splu(Kg[free][:,free].tocsc())
def solve(F): U=np.zeros(nd); U[free]=lu.solve(F[free]); return U
y=XY[un,1]; x=XY[un,0]
for lab,sel in (("h handle yanked up (slot lips)",(y>d["rail"]-d["slotHalf"]-2.5)&(y<d["edge"])&(np.abs(x+d["half"])<14)),("v handle yanked up",(x>d["rail"]-d["slotHalf"]-2.5)&(x<d["edge"])&(np.abs(y-d["half"])<14))):
    F=np.zeros(nd); s=un[sel]; F[3*s]=30/len(s); U=solve(F); r=U[3*s]; S=E*T/2/(1-nu**2)*np.array([(np.array([[1,nu,0],[nu,1,0],[0,0,.325]])@k2(0,0)@Ai)@U[z] for z in dof]); vm=np.sqrt(S[:,0]**2-S[:,0]*S[:,1]+S[:,1]**2+3*S[:,2]**2)
    print(f"{name} lid {T} mm, {lab} 30 N: lid lifts {r.mean():.2f} mm (max {r.max():.2f}) at the slot, peak stress {vm.max():.0f} MPa")
    if lab[0]=="h":
        lift=r.mean()+d["lidGap"]; f=(d["Ay"]-d["half"]-d["seamHalf"])/(d["rail"]-d["seamHalf"]),(d["Ay"]+d["half"]-d["seamHalf"])/(d["rail"]-d["seamHalf"])
        need=d["hT"]+d["pinProud"]; k=30/r.mean(); print(f"   plate rises {lift:.2f} at the handle; pin stays engaged until {need} mm at the pin, i.e. {need/f[1]:.1f} mm at the handle for the outer row: needs {k*(need/f[1]-d['lidGap']):.0f} N, inner row {k*(need/f[0]-d['lidGap']):.0f} N")
