from jt import *
import cProfile
t=time.time(); lp,x=joint(0,3,[0]*4,0,0,.5); print(time.time()-t, x[-1],len(lp.b))
t=time.time(); M=lp.matrix(); print("matrix",time.time()-t); t=time.time(); lp.solve(); print("solve",time.time()-t)
