# Independent voxel check: pitch 1/8, closed delta-neighbourhood of sampled tracks, 4D for one display via (x,q,z)
# plus an (x,y,p1,p2) style check of the decoy claim by direct scanning.
import numpy as np, itertools
from scipy import ndimage
def profile(i,j,n,x):      # active strand offset and height
    o=np.interp(x,[0,2,2+4*n,2+8*n,2+12*n,4+12*n],[0,0,4*i,4*i,0,0])
    z=np.interp(x,[0,2,2+4*n,2+8*n,2+12*n,4+12*n],[4*i,4*i,4*i,4*j,4*j,4*j]); return o,z
def run(rows,n):
    S=12*(n+1);L=12*n+4;k=len(rows);M=(2*k-1)*S;g=8
    off=np.array([1,4*n+2,1])*g; shape=((L+2)*g+1,(M+4*n+4)*g+1,(4*n+2)*g+1)
    V=np.zeros(shape,bool)
    def box(x,q,z): # closed cube radius 1/8 about a real point -> lattice points
        lo=[int(np.ceil((t-.125)*g+o-1e-9)) for t,o in zip((x,q,z),off)]; hi=[int(np.floor((t+.125)*g+o+1e-9)) for t,o in zip((x,q,z),off)]
        V[tuple(slice(max(a,0),b+1) for a,b in zip(lo,hi))]=1
    for i in range(1,len(rows[0])+1):
        for q in np.arange(0,M+1e-9,1/16): box(0,q,4*i)
    for a,row in enumerate(rows):
        for i,j in enumerate(row,1):
            if not j: continue
            for x in np.arange(0,L+1e-9,1/32):
                o,z=profile(i,j,n,x); box(x,2*a*S-o,z); box(x,(2*a+1)*S,4*j)
            for q in np.arange(2*a*S,(2*a+1)*S+1e-9,1/16): box(L,q,4*j)
    st=ndimage.generate_binary_structure(3,1)
    X=lambda x:int((x+1)*g)
    at=lambda lab,x0,x,q,z: lab[X(x)-x0,int((q+4*n+2)*g),int((z+1)*g)]
    lab,c=ndimage.label(V[X(1):X(L-1)+1],st)
    want={}
    for a,row in enumerate(rows):
        for i,j in enumerate(row,1):
            if j: want[i,a,0,j]=(at(lab,X(1),1,2*a*S,4*i),at(lab,X(1),L-1,2*a*S,4*j)); want[j,a,1,j]=(at(lab,X(1),1,(2*a+1)*S,4*j),at(lab,X(1),L-1,(2*a+1)*S,4*j))
    assert all(u==v!=0 for u,v in want.values()) and len({u for u,v in want.values()})==len(want)==c,(rows,c,want)
    l,c=ndimage.label(V[:X(1)+1],st); s={at(l,0,0,0,4*i) for i in range(1,len(rows[0])+1)}
    assert c==len(s)==len(rows[0]) and 0 not in s
    r,c=ndimage.label(V[X(L-1):],st); s={at(r,X(L-1),L,2*a*S,4*j) for a,row in enumerate(rows) for j in row if j}
    assert c==len(s)==sum(1 for row in rows for j in row if j)
inj=lambda n:[r for r in itertools.product([None]+list(range(1,n+1)),repeat=n) if len([j for j in r if j])==len({j for j in r if j})]
t=0
for n in (1,2): 
    for r in inj(n): run((r,),n); t+=1
for p in itertools.product(inj(2),repeat=2): run(p,2); t+=1
for r in inj(3): run((r,),3); t+=1
print('voxel ok',t)
# decoy break: directly simulate push y=3, n=2; pose exists at x iff p within guide [-1,9] with slack 1/8 in q and x'
def far(readings,u,n):
    best=0
    for x in np.arange(0,2+4*n+1e-9,1/64):
        if all(any(u+profile(i,i,n,x+e)[0]-.125<=4*n+1 for e in(-.125,0,.125)) for i in readings): best=x
        else: break
    return best
print('single',[far((i,),3,2) for i in(1,2)],'with visible 2',[far((2,i),3,2) for i in(1,2)])
