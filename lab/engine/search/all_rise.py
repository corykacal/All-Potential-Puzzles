# All Rise. Shared solver and plate generator. Run: imported by all_rise_search.py
# ALL RISE: N knobs, one bar. Each knob has its own little maze (W columns, H levels); the bar keeps them level.
# State = (level, place of each knob). Sideways moves are free, the bar moves one level if every knob has an open shaft there.
import random, sys, time, itertools
from collections import deque
def runs(hor,W):   # hor[x]=1 if x,x+1 joined
    r=[0]; 
    for x in range(W-1): r.append(r[-1] if hor[x] else r[-1]+1)
    return r
class Maze:
    def __init__(s,W,H,hor,ver): s.W,s.H,s.hor,s.ver=W,H,hor,ver; s.build()
    def build(s):
        s.R=[runs(s.hor[y],s.W) for y in range(s.H)]; s.up=[{} for _ in range(s.H)]; s.dn=[{} for _ in range(s.H)]
        for y in range(s.H-1):
            for x in range(s.W):
                if s.ver[y][x]:
                    a,b=s.R[y][x],s.R[y+1][x]; s.up[y].setdefault(a,set()).add(b); s.dn[y+1].setdefault(b,set()).add(a)
def rnd(W,H,rng,ph=.5,pv=.45): return Maze(W,H,[[rng.random()<ph for _ in range(W-1)] for _ in range(H)],[[rng.random()<pv for _ in range(W)] for _ in range(H-1)])
def solve(ms,starts,goal=None):
    H=ms[0].H; s=(0,)+tuple(m.R[0][x] for m,x in zip(ms,starts)); D={s:0}; par={s:None}; q=deque([s]); edges=0
    while q:
        u=q.popleft(); h=u[0]
        for d in (1,-1):
            if not 0<=h+d<H: continue
            opts=[(m.up if d>0 else m.dn)[h].get(r) for m,r in zip(ms,u[1:])]
            if any(o is None for o in opts): continue
            for t in itertools.product(*opts):
                v=(h+d,)+t; edges+=1
                if v not in D: D[v]=D[u]+1; par[v]=u; q.append(v)
    tops=[v for v in D if v[0]==H-1]
    if not tops: return None
    t=min(tops,key=D.get); path=[t]
    while par[path[-1]]: path.append(par[path[-1]])
    path=path[::-1]; hs=[p[0] for p in path]; rev=sum(1 for i in range(1,len(hs)-1) if (hs[i]-hs[i-1])!=(hs[i+1]-hs[i]))
    return D[t],rev,len(D),edges//2,path,D
def score(r,H): return -1 if r is None else r[1]*3+r[0]*.5+min(r[2],200)*.02
def mutate(ms,rng):
    k=rng.randrange(len(ms)); m=ms[k]; hor=[a[:] for a in m.hor]; ver=[a[:] for a in m.ver]
    for _ in range(rng.choice([1,1,2])):
        if rng.random()<.45: y=rng.randrange(m.H);x=rng.randrange(m.W-1);hor[y][x]=not hor[y][x]
        else: y=rng.randrange(m.H-1);x=rng.randrange(m.W);ver[y][x]=not ver[y][x]
    return ms[:k]+[Maze(m.W,m.H,hor,ver)]+ms[k+1:]
def show(ms):
    H=ms[0].H
    for y in range(H-1,-1,-1):
        print('   '+'   '.join(''.join('o'+('--' if x<m.W-1 and m.hor[y][x] else '  ') for x in range(m.W)) for m in ms))
        if y: print('   '+'   '.join(''.join(('|' if m.ver[y-1][x] else ' ')+'  ' for x in range(m.W)) for m in ms))
def alone(m,x):  # shortest climb of one knob by itself
    r=solve([m],[x]); return None if r is None else (r[0],r[1])
if __name__=='__main__':
    N,W,H,T,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]); rng=random.Random(seed); t0=time.time(); best=None;bs=-2; cur=None;cs=-2
    while time.time()-t0<T:
        if cur is None or rng.random()<.0003: cur=[rnd(W,H,rng) for _ in range(N)]; cs=score(solve(cur,[0]*N),H)
        c=mutate(cur,rng); s=score(solve(c,[0]*N),H)
        if s>=cs-(.5 if rng.random()<.05 else 0): cur,cs=c,s
        if s>bs: best,bs=c,s
    r=solve(best,[0]*N); deg={}
    print(f'N={N} W={W} H={H}: bar steps {r[0]}, turns of the bar {r[1]}, positions {r[2]}, links {r[3]}; each knob alone (steps, turns):',[alone(m,0) for m in best]); show(best); print('   heights',[p[0] for p in r[4]])
