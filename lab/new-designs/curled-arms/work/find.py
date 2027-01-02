import sys; sys.path[:0]=[__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")),__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit"))]
from rules import *; import random,time,pickle,itertools
from collections import deque
WORDS=["FFLL","FFRR","FLL","FRR","FFL","FFR","FFLLx"[:4],"FLLL"[:3],"FFFLL","FFFRR","FLFL","FRFR","FFRL","FFLR","FLFLL","FRFRR"]
def grade(b):
    """least moves to the exit bay from every setting: backwards search. A run of the ship in one line is still one step per bay."""
    N=len(b.arms); allk=[ks for ks in itertools.product(range(4),repeat=N) if b.fits(ks)]
    dist={}; q=deque()
    for ks in allk:
        if all(not rest_mast(b,ks,b.exit) for _ in(0,)): dist[(b.exit,ks)]=0; q.append((b.exit,ks))
    while q:
        s=q.popleft()
        for _,t in b.moves(s):
            if t not in dist: dist[t]=dist[s]+1; q.append(t)
    return dist
@lru_cache(None)
def rm1(w,k,dx,dy): return hit(rest(w,0,0,k),mast(dx,dy))
def rest_mast(b,ks,c): return any(rm1(w,ks[i],c[0]-x,c[1]-y) for i,(w,x,y) in enumerate(b.arms))
def rnd(rng,nx,ny,N,nw):
    while 1:
        vs=[(x,y) for x in range(nx+1) for y in range(ny+1)]; ps=rng.sample(vs,N)
        arms=[(rng.choice(WORDS),*p) for p in ps]; e=[(i,j,0) for i in range(nx-1) for j in range(ny)]+[(i,j,1) for i in range(nx) for j in range(ny-1)]
        b=Board(nx,ny,arms,rng.sample(e,nw),(nx-1,rng.randrange(ny)))
        if sum(all(r) for r in b.static)==0: return b
def turnsum(dist): return max(dist.values()) if dist else 0
if __name__=="__main__":
    seed,secs,nx,ny,N,nw=map(int,sys.argv[1:7]); rng=random.Random(seed); t0=time.time(); best=[];n=0
    while time.time()-t0<secs:
        b=rnd(rng,nx,ny,N,nw); d=grade(b); s=turnsum(d); n+=1; stale=0
        while stale<60 and time.time()-t0<secs:
            arms=list(b.arms); walls=set(b.walls); u=rng.random(); i=rng.randrange(N)
            if u<.4: arms[i]=(rng.choice(WORDS),*arms[i][1:])
            elif u<.8: 
                p=(rng.randrange(nx+1),rng.randrange(ny+1))
                if p in [a[1:] for a in arms]: continue
                arms[i]=(arms[i][0],*p)
            elif walls: walls.discard(rng.choice(sorted(walls))); walls.add((rng.randrange(nx-1),rng.randrange(ny-1),rng.randrange(2)))
            b2=Board(nx,ny,arms,walls,b.exit)
            if any(all(r) for r in b2.static): stale+=1; continue
            d2=grade(b2); s2=turnsum(d2); n+=1
            if s2>=s: stale=0 if s2>s else stale+1; b,d,s=b2,d2,s2
            else: stale+=1
        best.append((s,len(d),b.arms,sorted(b.walls),b.exit)); best.sort(key=lambda z:-z[0]); print(round(time.time()-t0),n,s,len(d),flush=True)
    for z in best[:3]: print(z)
    pickle.dump((nx,ny,best[:20]),open(f"k{seed}.pkl","wb"))
