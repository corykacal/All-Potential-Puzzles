# Comeback. Balance sums on the triangular grid. Run: imported by comeback.py
# LEVEL: weights slide on a ring of six bays plus lay-bys; the tray sits on a point in the middle. Solved = it balances.
# Bays sit on a triangular lattice so the imbalance is a whole number of steps: nothing is "nearly level".
import numpy as np, itertools, sys, time
from collections import deque
def cells(lay):   # axial coords (q,r); ring of six, lay-by k sits outside ring bays k and k+1
    ring=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    out=[(ring[k][0]+ring[(k+1)%6][0],ring[k][1]+ring[(k+1)%6][1]) for k in lay]
    return ring+out
def graph(C,cut=()):
    nb={(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)}; n=len(C); a=[[] for _ in C]
    for i in range(n):
        for j in range(n):
            if (C[i][0]-C[j][0],C[i][1]-C[j][1]) in nb and (i,j) not in cut and (j,i) not in cut: a[i].append(j)
    return a
def perms(n): 
    P=np.array(list(itertools.permutations(range(n))),dtype=np.int8); return P
def study(lay,N,wmax,top=5,T=40):
    C=cells(lay); n=len(C); assert N==n-1; P=perms(n)  # P[s][cell]=token, token 0 = empty
    q=np.array([c[0] for c in C]); r=np.array([c[1] for c in C]); out=[]; t0=time.time()
    for W in itertools.combinations(range(1,wmax+1),N):
        w=np.array((0,)+W); M=w[P]; X=M@q; Y=M@r; bal=(X==0)&(Y==0); k=int(bal.sum())
        d2=X*X+X*Y+Y*Y; near=int((d2==1).sum())
        if k: out.append((k,near,W))
        if time.time()-t0>T: break
    out.sort(); return C,P,out
def depth(C,P,W):
    n=len(C); a=graph(C); w=(0,)+tuple(W); idx={p:i for i,p in enumerate(map(tuple,P.tolist()))}; D={}; dq=deque()
    for p in idx:
        if sum(w[t]*c[0] for t,c in zip(p,C))==0 and sum(w[t]*c[1] for t,c in zip(p,C))==0: D[p]=0; dq.append(p)
    while dq:
        p=dq.popleft(); e=p.index(0)
        for j in a[e]:
            l=list(p); l[e],l[j]=l[j],0; l=tuple(l)
            if l not in D: D[l]=D[p]+1; dq.append(l)
    return len(D),max(D.values()),[p for p in D if D[p]==0]
if __name__=='__main__':
    for lay,N,wm in (((0,),6,9),((0,2),7,10),((0,3),7,10)):
        C,P,out=study(lay,N,wm); print('bays',len(C),'weights',N,'sets with a balance',len(out),'fewest balanced positions:',out[:4])
        for k,near,W in out[:2]:
            s,d,g=depth(C,P,W); print('   weights',W,'balanced',k,'of',len(P),'one step off',near,'| reachable',s,'farthest position',d,'slides | e.g.',[((0,)+W)[t] for t in g[0]])
