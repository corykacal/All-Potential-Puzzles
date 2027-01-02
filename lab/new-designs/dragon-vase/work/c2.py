import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
import sketch_it as k, numpy as np
v=np.asarray(k.DRAGON.to_mesh().vert_properties)[:,:3]; best=[]
for r in range(40,140,5):
  for t in range(60,112,4):
    a=np.radians(r); q=v-[0,0,95]; q=np.c_[q[:,0]*np.cos(a)-q[:,1]*np.sin(a),q[:,0]*np.sin(a)+q[:,1]*np.cos(a),q[:,2]]
    b=np.radians(t); z=-q[:,0]*np.sin(b)+q[:,2]*np.cos(b)
    lo=v[:,2]<60; hi=v[:,2]>135; best.append((round(abs(z[lo].min()-z[hi].min()),1),r,t,round(z.max()-z.min())))
print(sorted(best)[:12])
