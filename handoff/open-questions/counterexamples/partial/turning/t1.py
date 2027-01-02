from geo import *
import time
F=[[(0,True),(1,True)],[(1,False),(0,False)]]
b=PR(2,F); w=World(b,0.1)
print([x.n for x in w.b],w.w.n)
# sliding enumeration at gap zero
H=b.hollow; P=b.parts()
import itertools
def fits(C,d): return all(H(x+d[0],y+d[1],z+d[2]) for x,y,z in C)
pl=[[d for d in itertools.product(range(-3,4),repeat=3) if fits(C,d)] for C in P]
print(pl)
ok=[]
for a in itertools.product(*pl):
    S=[{(x+d[0],y+d[1],z+d[2]) for x,y,z in C} for C,d in zip(P,a)]
    if all(not S[i]&S[j] for i in range(4) for j in range(i)): ok.append(a)
print(len(ok),sorted({(a[0][1],a[1][1]) for a in ok}))
q=np.zeros((4,6)); q[1,1]=1; q[2,0]=1; q[3,0]=1
t=time.time(); print(w.clear(q,detail=True),time.time()-t)
