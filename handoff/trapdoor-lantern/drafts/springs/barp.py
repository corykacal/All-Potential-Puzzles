import numpy as np, sys
sys.argv=['x','/dev/null','.','0']
import trimesh, manifold3d as m3, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
def man(p):
    m=trimesh.load(p); return m3.Manifold(m3.Mesh(np.asarray(m.vertices,np.float32),np.asarray(m.faces,np.uint32)))
fig,ax=plt.subplots(1,2,figsize=(16,13))
d='/tmp/w_springs/out_seed5_medium/stl/'
for n,c in(('bar0','b'),('bar0_seat','g'),('bar0_flex','m'),('base','k')):
    for p in man(d+n+'.stl').rotate((0,90,0)).slice(-35).to_polygons():
        p=np.vstack([p,p[:1]]); 
        for a in ax: a.plot(p[:,1],-p[:,0],c,lw=1)
ax[0].set_xlim(-14,14);ax[0].set_ylim(-26,12);ax[1].set_xlim(-20,20);ax[1].set_ylim(-26,125)
for a in ax:a.set_aspect('equal');a.grid(alpha=.3)
plt.tight_layout();plt.savefig('/tmp/w_springs/barp.png',dpi=55)
