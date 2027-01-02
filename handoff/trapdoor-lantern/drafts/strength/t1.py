import sys,time; sys.path[:0]=["/home/user/work/lantern/final/strength","/tmp/w_strength/py"]
from fe3d import *
# check: a plain cantilever 20 x 5 x 1.6
m=trimesh.creation.box((8,1.6,20)); m.apply_translation((0,0,10)); m.export("/tmp/w_strength/beam.stl")
for h in (.8,.4):
    t=time.time(); P=Part("/tmp/w_strength/beam.stl",h,at=(0,.8,0)); N=P.node
    held=np.repeat((N[:,2]<.01)[:,None],3,1); F=P.patch(abs(N[:,2]-20)<.01,(0,10,0)); U,=P.solve(held,[F])
    u,f,b=P.use(U,(0,0,1)); I=8*1.6**3/12; print(h,len(P.cen),"d",(F*U).sum()/10,"beam",10*20**3/3/3000/I,"sig/25",worst(b,h),10*20/(8*1.6**2/6)/25, 'mid', worst(b[abs(P.cen[:,2]-10)<h*.6],h,.5),10*10/(8*1.6**2/6)/25,"t %.1f"%(time.time()-t))
