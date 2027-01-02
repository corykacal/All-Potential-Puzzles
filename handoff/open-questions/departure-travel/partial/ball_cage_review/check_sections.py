"""Second check of the sections in research/universal/ball_cage.md.

For unturned parts and each fixed marker position x it computes the three Betti numbers of
the set of all other legal coordinates (ball in the block, play of the block along x), on a
grid of pitch 1/40 near walls. It uses only boxes and balls, not the formulas of the note, and
compares with the number of intervals that the note states. Needs numpy and scipy, 20 seconds.
"""
import numpy as np, itertools, math, time
from scipy import ndimage
def solid_boxes(n,edges):
    m=len(edges);top=4*m+4;h=1.05;L=12.;w=.6
    H=[((-2,h),(-h,top+h),(4*s-h,4*s+h)) for s in range(1,n+1)]
    for e,(i,j) in enumerate(edges,1):
        i,j=min(i,j),max(i,j);y=4*e
        H+=[((0,L),(y-h,y+h),(4*s-h,4*s+h)) for s in (i,j)]
        H+=[((L-1,L+3),(y-h,y+h),(4*i-h,4*j+h)),((-2,L),(y-w,y+w),(4*i,4*j))]
    H=np.array(H)
    out=((-2,L+6),(-5,top+5),(0,4*n+5))
    C=[np.array(sorted({*out[a],*H[:,a].ravel()})) for a in range(3)]
    # merge cells along z then y to cut the count
    M=[(c[1:]+c[:-1])/2 for c in C]
    X=np.stack(np.meshgrid(*M,indexing='ij'),-1)
    free=np.zeros(X.shape[:3],bool)
    for b in H: free|=((b[:,0]<X)&(X<b[:,1])).all(-1)
    S=~free; B=[]
    for i in range(S.shape[0]):
        for j in range(S.shape[1]):
            k=0
            while k<S.shape[2]:
                if S[i,j,k]:
                    k2=k
                    while k2+1<S.shape[2] and S[i,j,k2+1]:k2+=1
                    B.append(((C[0][i],C[0][i+1]),(C[1][j],C[1][j+1]),(C[2][k],C[2][k2+1])));k=k2
                k+=1
    return np.array(B)
def betti(A):
    st=np.ones((3,3,3))
    f6=ndimage.generate_binary_structure(3,1)
    # cubical complex on full vertex set: 6-connected vertices; complement 26-connected
    b0=ndimage.label(A,f6)[1]
    P=np.pad(A,1); b2=ndimage.label(~P,st)[1]-1
    chi=0
    for d in itertools.product((0,1),repeat=3):
        B=A
        for a in range(3):
            if d[a]: B=np.logical_and(np.take(B,range(1,B.shape[a]),a),np.take(B,range(B.shape[a]-1),a))
        chi+=(-1)**sum(d)*B.sum()
    return b0,int(b0+b2-chi),b2
def run(n,edges,r,c):
    p=.025; B=solid_boxes(n,edges); m=len(edges); top=4*m+4
    gy=sorted({round(4*e/p)+i for e in range(1,m+1) for i in range(-46,47)}|{round(v/p) for v in np.arange(0,top+.01,.5)}|{round(t/p)+i for t in (0,top) for i in range(-4,5)})
    gz=sorted({round(4*s/p)+i for s in range(1,n+1) for i in range(-14,15)}|{round(v/p) for v in np.arange(3,4*n+1.01,.25)})
    Y,Z=np.meshgrid(np.array(gy)*p,np.array(gz)*p,indexing='ij')
    def sl(qx):
        ok=np.ones(Y.shape,bool); dx=np.maximum(0,np.maximum(B[:,0,0]-qx,qx-B[:,0,1]))
        for b,d in zip(B,dx):
            if d>=r: continue
            dy=np.maximum(0,np.maximum(b[1,0]-Y,Y-b[1,1]));dz=np.maximum(0,np.maximum(b[2,0]-Z,Z-b[2,1]))
            ok&=dy*dy+dz*dz+d*d>=r*r-1e-9
        return ok
    cache={}
    def S(i):
        if i not in cache: cache[i]=sl(i*p)
        return cache[i]
    rho=math.sqrt(r*r-.36);Xm=1.05-r+c;Xp=11+rho-c;kap=1.05-rho; k=round(c/p)
    deg=sum(1 for e in edges for _ in e); passes=sum(max(e)-min(e)-1 for e in edges)
    bad=0;seen={}
    xs=[i for i in range(-k,round((12+c)/p)+1) if i*p<3.5 or i*p>9.6 or i%16==0]
    for i in xs:
        A=np.stack([S(i-u) for u in range(-k,k+1)])
        x=i*p
        want=n if x<=Xm+1e-9 else deg+(passes if x<=kap+c+1e-9 else 0) if x<Xp-1e-9 else m
        got=betti(A)
        seen.setdefault(got,[]).append(round(x,3))
        if got!=(want,0,0): bad+=1; print('  differs',x,got,want)
    print(n,edges,r,c,'X-',round(Xm,3),'X+',round(Xp,3),'sections',len(xs),'bad',bad,{k:(v[0],v[-1],len(v)) for k,v in seen.items()},flush=True)
t=time.time()
for r,c in ((1.,.05),(1.025,.025)):
    run(2,((1,2),(1,2)),r,c); run(3,((1,3),(1,2),(3,1)),r,c); run(4,((1,4),(2,3)),r,c)
print(time.time()-t)
