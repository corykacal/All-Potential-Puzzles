import trimesh, numpy as np, sys, manifold3d as m3
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
def man(p):
    m=trimesh.load(p); return m3.Manifold(m3.Mesh(np.asarray(m.vertices,np.float32),np.asarray(m.faces,np.uint32)))
# sec.py out.png dir z1,z2,.. part:color ... [-box x0 x1 y0 y1]
a=sys.argv; out,d,zs=a[1],a[2],[float(z) for z in a[3].split(",")]; box=None; parts=[]
i=4
while i<len(a):
    if a[i]=="-box": box=[float(v) for v in a[i+1:i+5]]; i+=5
    else: parts.append(a[i].split(":")); i+=1
n=len(zs); c=min(n,3); r=-(-n//c)
fig,ax=plt.subplots(r,c,figsize=(9*c,9*r),squeeze=False)
M=[(man(d+"/"+p+".stl"),col) for p,col in parts]
for q,z in zip(ax.flat,zs):
    for m,col in M:
        for p in m.slice(z).to_polygons():
            p=np.vstack([p,p[:1]]); q.plot(p[:,0],p[:,1],col,lw=1)
    q.set_aspect('equal'); q.set_title(f"z={z}"); q.grid(alpha=.3)
    if box: q.set_xlim(box[0],box[1]); q.set_ylim(box[2],box[3])
plt.tight_layout(); plt.savefig(out,dpi=55)
