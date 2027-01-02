import sys; sys.path.insert(0,'/home/user/work/lantern/final/marble')
import marble as mb, numpy as np, trimesh, math
plate = trimesh.creation.box((400, 400, 10)); plate.apply_translation((0, 0, -5))
M=mb.soup([(plate.vertices,plate.faces)])
for dt in (4e-5,2e-5,1e-5,5e-6):
  for e in (.3,.5,.8):
    S,_,_=mb.run(M,[0],[],(1.3,.7,32),kind=np.array([0]),tend=.3,e=e,dt=dt); n=int(np.argmax(S[:,3]<8.05))+3; h=S[n:n+110,3].max()-8; print(dt,e,round(math.sqrt(h/24),3), mb.damping(e))
