import numpy as np
from scipy.optimize import linprog
C=60;L=72
def disp(q):  # rows: displacement of point q under (tx,ty,tz,wx,wy,wz)
    x,y,z=q
    return np.hstack([np.eye(3),np.array([[0,z,-y],[-z,0,x],[y,-x,0]])])
def cons(off,g,s):
    rows=[];rhs=[]
    for x in (off,C):
        for y in (0,C): rows.append(-disp((x,y,C))[2]);rhs.append(0)
    for x in (27,56):
        for y in (4.5,15.5): rows.append(disp((x,y,C+3))[2]);rhs.append(g)
        v=disp((x,10,C+1.5))[1];rows+=[v,-v];rhs+=[s,s]
    return np.array(rows),np.array(rhs,float)
def mx(c,A,b):
    # along translation is the free play, fix it
    r=linprog(-c,A_ub=A,b_ub=b,A_eq=[[1,0,0,0,0,0]],b_eq=[0],bounds=[(None,None)]*6)
    return -r.fun if r.status==0 else np.inf
for g,s in((.1,.2),(.2,.3),(.3,.3),(.4,.5)):
    a=b=c=0
    for o in range(0,22,7):
        A,B=cons(o,g,s)
        for o2 in range(0,22,7):
            v=disp((65,27+o2,61.5))[0]-disp((27+o,61.5,65))[0]
            a=max(a,mx(v,A,B),mx(-v,A,B))
            v=disp((65,27+o2,61.5))[1]; c=max(c,mx(v,A,B),mx(-v,A,B))
        v=disp((27+o,61.5,65))[2]; b=max(b,mx(v,A,B),mx(-v,A,B))
    print(g,s,'readings',round(a,2),'lift at pin',round(b,2),'across at maze',round(c,2),'sum',round(a+b+c,2))
