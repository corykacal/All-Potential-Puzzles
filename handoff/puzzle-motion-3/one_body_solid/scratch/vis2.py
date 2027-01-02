from vis import *
P=[(0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,1,1),(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,2,0),(0,2,0),(-1,2,0),(-1,1,0),(-1,0,0)]
cs=cubes(P)
lo=[min(c[i] for c in cs) for i in range(3)];hi=[max(c[i] for c in cs)+1 for i in range(3)]
print(len(P),len(set(P)),wind(P),len(cs),lo,hi)
b=invisible(cs,lo,hi); print(len(b),b[:60])
def spiral(n):
    # n turns around the axis (1/2,1/2): turn k at level k on the unit square, last turn outside at level 0
    out=[(0,0,0),(1,0,0),(1,1,0),(0,1,0)]
    for k in range(1,n):
        out+=[(0,1,k),(0,0,k),(1,0,k),(1,1,k)] if k==1 else [(0,1,k-1)][:0]
    return out
# search: depth first over self avoiding polygons in a small box with winding 2 and no invisible cells
import math,time
t0=time.time()
best=None
box=[(-1,2),(-1,2),(0,1)]
def ang(a,b):
    u=math.atan2(a[1]-.5,a[0]-.5);v=math.atan2(b[1]-.5,b[0]-.5)
    return (v-u+math.pi)%(2*math.pi)-math.pi
found=[]
def dfs(path,seen,tot,L):
    if time.time()-t0>25: return
    a=path[-1]
    if len(path)==L:
        if sum(abs(x-y) for x,y in zip(a,path[0]))==1 and abs(tot+ang(a,path[0])-4*math.pi)<1e-6:
            cs=cubes(path)
            lo=[min(c[i] for c in cs) for i in range(3)];hi=[max(c[i] for c in cs)+1 for i in range(3)]
            b=invisible(cs,lo,hi)
            found.append((len(b),list(path)))
        return
    r=L-len(path)
    if sum(abs(x-y) for x,y in zip(a,path[0]))>r: return
    for ax in range(3):
        for s in (1,-1):
            b=list(a); b[ax]+=s; b=tuple(b)
            if not box[ax][0]<=b[ax]<=box[ax][1] or b in seen: continue
            t=tot+ang(a,b)
            if t<-1 or t+ (r-1)*1.58<4*math.pi-1.6: continue
            seen.add(b); path.append(b); dfs(path,seen,t,L); path.pop(); seen.discard(b)
for L in (10,12,14):
    found=[]
    dfs([(0,0,0)],{(0,0,0)},0,L)
    found.sort()
    print(L,len(found),found[:3],time.time()-t0)
    if found and found[0][0]==0: break
