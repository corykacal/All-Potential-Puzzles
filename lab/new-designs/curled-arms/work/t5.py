import climb2 as c2, pickle, time
from climb2 import *
for fn in("e1.pkl","c1.pkl"):
  for s,g in pickle.load(open(fn,"rb"))[:36:12]:
    b=board(g); t=time.time(); H,c,f=b.phases(minpop=8); print(H,c[1:H+2].tolist(),round(time.time()-t,3))
