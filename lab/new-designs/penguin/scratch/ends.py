from body import *
s=read(["._GG_.","aaGGbb","___fcc",".ddf_.","..ee.."]); x=explore(s,moves); d={s:0}; L=[s]
for k in range(19): 
    L=list({t for u in L for _,t in x["_edges"][u] if t not in d}); d.update({t:k+1 for t in L})
g=sorted((abs(weight(u)[1]),show(u),rests(u)) for u in L if goal(u)); print(len(g)); [print(*a) for a in g[:5]]
import numpy as np
for nm,u in(("start",s),("end",[u for u in L if goal(u)][0])):
    P=[plate(),shell()]+[a for a,_ in decor()]+[place(t,p) for t,p in u]; m=sum(a.volume() for a in P)
    z=0
    for a in P:
        g_=a.to_mesh(); v=np.asarray(g_.vert_properties)[:,:3].astype(float); f=np.asarray(g_.tri_verts); A,B,C_=v[f[:,0]],v[f[:,1]],v[f[:,2]]; z+=(np.einsum("ij,ij->i",A,np.cross(B,C_))/6*(A+B+C_)[:,2]/4).sum()
    print(nm,"depth of centre %.1f of %.0f"%(z/m,D), "height %.0f width %.0f"%(HY+r+R,2*R))
