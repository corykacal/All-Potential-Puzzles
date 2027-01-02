# Snug. Overlap test of all 64 positions and worst rattle. Needs numpy. Run: python snug_fit.py
# SNUG final layout, 72 mm cube: core 60, plates 12, 4 stops of 7 mm. 1 mm voxels for the overlap test, plus the looseness LP at the true key position.
import numpy as np, sys, itertools
# SNUG, flat layout: solid core cube C, three face plates of thickness t, each held to the core by one T-key in a straight slot,
# neighbours coupled by a headed pin in a slot maze. One plate against the rigid core (worst case, neighbour pins ignored).
import numpy as np, sys
def simplex(c,A,b):
    m,n=A.shape; T=np.zeros((m+1,2*n+m+1)); T[:m,:n]=A; T[:m,n:2*n]=-A; T[:m,2*n:2*n+m]=np.eye(m); T[:m,-1]=b; T[-1,:n]=-c; T[-1,n:2*n]=c
    for it in range(4000):
        neg=np.where(T[-1,:-1]<-1e-9)[0]
        if len(neg)==0: break
        j=int(neg[0]) if it>1000 else int(np.argmin(T[-1,:-1]))
        col=T[:m,j]; pos=col>1e-9
        if not pos.any(): return np.inf
        r=np.full(m,np.inf); r[pos]=T[:m,-1][pos]/col[pos]; i=int(np.argmin(r)); T[i]/=T[i,j]; f=T[:,j].copy(); f[i]=0; T-=np.outer(f,T[i])
    return T[-1,-1]

C,t,p,n=60,12,7,4; L=C+t; tr=p*(n-1); M=L+tr+4
def cyc(pt,k):            # map X-frame (along, across, height) to world axes for plate k: along=k, across=k+1, height=k+2
    o=[0,0,0]; o[k]=pt[0];o[(k+1)%3]=pt[1];o[(k+2)%3]=pt[2]; return o
def box(A,lo,hi,k,val=True,off=0):
    a=cyc(lo,k);b=cyc(hi,k); a[k]+=off;b[k]+=off; A[a[0]:b[0],a[1]:b[1],a[2]:b[2]]=val
def plateV(k,off):
    A=np.zeros((M,M,M),bool); box(A,(0,0,C),(L,C,L),k,True,off)
    if k==0: box(A,(C,C,C),(L,L,L),k,True,off)
    box(A,(39,22,C+3),(70,53,L),k,False,off)            # maze window, 3 mm floor left
    box(A,(4,4,C+3),(57,16,L),k,False,off)              # lane for the key head
    box(A,(6,6,C),(56,14,C+3),k,False,off)              # lane slot
    return A
core=np.zeros((M,M,M),bool); core[:C,:C,:C]=True
tot=core.astype(int)
solid=[np.zeros((M,M,M),bool) for _ in range(3)]
for k in range(3):
    box(solid[k],(0,0,C),(L,C,L),k); 
    if k==0: box(solid[k],(C,C,C),(L,L,L),k)
    tot+=solid[k]
print("closed outline: every cell of the %d mm cube filled exactly once:"%L,bool((tot[:L,:L,:L]==1).all() and tot.sum()==L**3))
bad=0; minwall=99
def pinV(k,offs):         # headed pin fixed in plate k+1's edge, working in plate k's maze. head 9 mm across, 2.5 high, above the 3 mm floor
    b=(k+1)%3; A=np.zeros((M,M,M),bool); box(A,(65-5,27-5+offs[b],C+3),(65+5,27+5+offs[b],C+6),k); return A
def keyV(k): A=np.zeros((M,M,M),bool); box(A,(27,5,C+3),(56,15,C+6),k); return A      # key fixed in the core
for offs in itertools.product(range(0,tr+1,p),repeat=3):
    P=[plateV(k,offs[k]) for k in range(3)]; parts=[core]+P+[pinV(k,offs) for k in range(3)]+[keyV(k) for k in range(3)]
    s=sum(a.astype(np.int16) for a in parts)
    if (s>1).any(): bad+=1
print("poses with any overlap between core, plates, pin heads and key heads: %d of %d"%(bad,n**3))
def loose(g,s,off,keyy=10,hw=11,kx=(27,56)):
    rows=[];rhs=[]
    d=lambda q:np.hstack([np.eye(3),np.array([[0,q[2],-q[1]],[-q[2],0,q[0]],[q[1],-q[0],0]])])
    for x in (off,C):
        for y in (0,C): rows.append(-d((x,y,C))[2]);rhs.append(0)
    for x in kx:
        for y in (keyy-hw/2,keyy+hw/2): rows.append(d((x,y,C+3))[2]);rhs.append(g)
        v=d((x,keyy,C+1.5))[1];rows+=[v,-v];rhs+=[s,s]
    v=d((40,keyy,C+1.5))[0];rows+=[v,-v];rhs+=[s,s]
    A=np.array(rows);b=np.array(rhs,float)+1e-9
    return [max(simplex(sg*d((x,y,z))[ax],A,b) for x in (off,L+off) for y in (0,C) for z in (C,L) for sg in (1,-1)) for ax in (1,2)]
for g,s in ((0.2,0.3),(0.2,0.2),(0.1,0.2)):
    a=loose(g,s,0);b=loose(g,s,tr); print("key under-head play %.1f, side play %.1f: closed: sideways %.2f mm, lift %.2f mm; fully out: %.2f, %.2f"%(g,s,*a,*b))
