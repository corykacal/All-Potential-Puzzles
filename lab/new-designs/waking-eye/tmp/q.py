from p1 import *
for m,s in ((L,-1),(R,1)):
    for x in m.decompose():
        b=x.bounding_box(); c=[(b[i]+b[i+3])/2 for i in range(3)]
        print(s,round(x.volume()),[round(v,1) for v in b],"az",round(math.degrees(math.atan2(c[0],c[2]))),"lat",round(math.degrees(math.asin(c[1]/np.linalg.norm(c)))))
