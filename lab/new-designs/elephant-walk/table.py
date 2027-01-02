# collision tables: piece 0 mother, 1 father, 2 calf; offsets of j relative to i in whole mm
from parts import *
from shapely.prepared import prep
G=[elephant2("up"),elephant2(),elephant2(tail=False,k=.86)]
R,Q=64,48
def table():
    T=np.zeros((3,3,2*R+1,2*Q+1),np.uint8)
    for i in range(3):
        for j in range(i+1,3):
            pi=prep(G[i].buffer(-.02))
            for dx in range(-R,R+1):
                for dy in range(-Q,Q+1):
                    if pi.intersects(affinity.translate(G[j],dx,dy)):
                        T[i,j,dx+R,dy+Q]=1; T[j,i,R-dx,Q-dy]=1
    return T
if __name__=="__main__":
    T=table(); T.tofile("table.bin")
    f=lambda i,j,dx,dy:T[i,j,dx+R,dy+Q]
    for n,i,j in (("father holds mother",1,0),("calf holds father",2,1),("calf holds mother",2,0)):
        print(n,"fits",not f(i,j,36,0),"pull",f(i,j,37,0),"push",f(i,j,35,0),"lower",f(i,j,36,-1),"lift free",not any(f(i,j,36,k) for k in range(0,48)))
    print("bump in line father>mother at", [d for d in range(20,64) if f(1,0,d,0)][-1]+1, "from below", [d for d in range(-48,0) if f(1,0,36,d)][0]-1)
    print("father from left, calf right (no tail):",[d for d in range(20,64) if f(1,2,d,0)][-1]+1)
