import numpy as np, trimesh
S="/home/user/work/lantern/final/cad/out/seed9_medium/stl/"
_c={}
def tri(n):
    if n not in _c: _c[n]=trimesh.load_mesh(S+n+".stl").triangles
    return _c[n]
def cast(T,o,d):
    o=np.array(o,float)+np.array([1.3e-4,2.1e-4,1.7e-4]); d=np.array(d,float); d/=np.linalg.norm(d)
    a,b,c=T[:,0],T[:,1],T[:,2]; e1,e2=b-a,c-a; h=np.cross(d,e2); det=(e1*h).sum(1); ok=np.abs(det)>1e-12
    f=np.where(ok,1/np.where(ok,det,1),0); s=o-a; u=f*(s*h).sum(1); q=np.cross(s,e1); v=f*(q@d); t=f*(e2*q).sum(1)
    return np.unique(np.round(t[ok&(u>=0)&(v>=0)&(u+v<=1)],3))
