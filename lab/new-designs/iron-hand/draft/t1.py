from s1 import *
t=time.time()
e=crescent(17,10); m=crescent(30,16)
f=free_space([e,e,m],[(-22,22),(22,22),(0,-17)],None); print(time.time()-t, f.mean()); print(measure(f),time.time()-t)
e=e.union(lash(17,60,7)).union(lash(17,90,7)).union(lash(17,120,7))
f=free_space([e,e,m],[(-22,22),(22,22),(0,-17)],None); print(time.time()-t, f.mean()); print(measure(f),time.time()-t)
