"""Shortest play of a board in hand changes, at 128 angles and fine ship steps. A move = one arm (with the ship following or not), others at rest."""
import fast as f1, numpy as np, heapq, math, pickle, sys
import climb2 as c2
from collections import deque
def fine(g,ds=2.,D=None,clr=.5,rm=3.):
    return f1.Board([c2.geo(a) for a in g["arms"]],g["masts"],[c2.HEAD]+g["rocks"],D=D or int(144/ds),d0=-54.,ds=ds,clr=clr,rm=rm)
def legal(b,d,a,bb,e): return b.A[0][d,a] and b.A[1][d,bb] and b.A[2][d,e] and b.B[0,1][a,bb] and b.B[0,2][a,e] and b.B[1,2][bb,e]
def patch(b,s,i):
    """all (d,t) reachable with arm i and the ship, others at rest. returns dict->parent"""
    o=[j for j in range(3) if j!=i]; th=list(s[1:])
    ok=b.A[i].astype(bool).copy()
    for j in o:
        ok&=b.A[j][:,th[j]].astype(bool)[:,None]; B=b.B[min(i,j),max(i,j)]; ok&=(B[:,th[j]] if i<j else B[th[j],:]).astype(bool)[None]
    st=(s[0],th[i]); par={st:None}; q=deque([st])
    while q:
        d,t=q.popleft()
        for n in((d,(t+1)%128),(d,(t-1)%128),(d+1,t),(d-1,t)):
            if 0<=n[0]<b.D and ok[n] and n not in par: par[n]=(d,t); q.append(n)
    return par
def route(b,dep,s):
    """walk down the depth table; prefer next places that lie deepest inside the next layer"""
    R=[]
    while s[0]<b.D-1:
        k=dep[s]; best=None
        for i in range(3):
            par=patch(b,s,i)
            if k==1:
                c=[x for x in par if x[0]==b.D-1]
            else:
                c=[x for x in par if 0<dep[tuple([x[0]]+[x[1] if j==i else s[1+j] for j in range(3)])]<k]
            if c:
                def cost(x):
                    n=0;y=x
                    while par[y] is not None: n+=1;y=par[y]
                    return n
                x=min(c,key=cost); L=cost(x)
                if best is None or L<best[0]:
                    pth=[x]
                    while par[pth[-1]] is not None: pth.append(par[pth[-1]])
                    best=(L,i,x,pth[::-1])
        L,i,x,pth=best; n=[x[0],*s[1:]]; n[1+i]=x[1]; R.append((i,pth,tuple(n))); s=tuple(n)
    return R
if __name__=="__main__":
    r=pickle.load(open(sys.argv[1],"rb")); g=r[int(sys.argv[2])][1]; b=fine(g); H,c,f,dep=b.hands(minpop=60,depth=True)
    s=max(zip(*np.nonzero(dep==H)),key=lambda s:-s[0]); s=tuple(map(int,s)); print(H,s)
    for i,p,n in route(b,dep,s):
        dd=[q[0] for q in p]; print("arm",i,"turn",round((p[-1][1]-p[0][1]+64)%128*2.8-180),"ship",[2*(dd[k]) for k in range(len(dd)) if k in(0,len(dd)-1) or (dd[k]-dd[k-1])*(dd[min(k+1,len(dd)-1)]-dd[k])<0],"->",n)
