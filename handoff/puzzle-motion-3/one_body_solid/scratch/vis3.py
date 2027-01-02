import math,time,sys
from vis import cubes,invisible,wind
t0=time.time()
def ang(a,b):
    u=math.atan2(a[1]-.5,a[0]-.5);v=math.atan2(b[1]-.5,b[0]-.5)
    return (v-u+math.pi)%(2*math.pi)-math.pi
def search(L,box,start=(0,0,0),limit=20):
    found=[]; path=[start]; seen={start}
    t1=time.time()
    def dfs(tot):
        if time.time()-t1>limit: return
        a=path[-1]; d=sum(abs(x-y) for x,y in zip(a,path[0]))
        if len(path)==L:
            if d==1 and abs(tot+ang(a,path[0])-4*math.pi)<1e-6:
                cs=cubes(path)
                lo=[min(c[i] for c in cs) for i in range(3)];hi=[max(c[i] for c in cs)+1 for i in range(3)]
                found.append((len(invisible(cs,lo,hi)),list(path)))
            return
        r=L-len(path)
        if d>r+1: return
        for ax in range(3):
            for s in (1,-1):
                b=list(a); b[ax]+=s; b=tuple(b)
                if b[ax]<box[ax][0] or b[ax]>box[ax][1] or b in seen: continue
                t=tot+ang(a,b)
                if t+r*1.5708<4*math.pi-1e-6: continue
                seen.add(b); path.append(b); dfs(t); path.pop(); seen.discard(b)
    dfs(0.0)
    found.sort()
    return found
