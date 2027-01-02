# All Rise. Searches plates of knob mazes. Run: python all_rise_search.py 3 4 8 20 1  (knobs, columns, levels, seconds, seed)
import sys,random,time,math
from all_rise import *
# knobs start at column 0 of the bottom level; a plate must have: every maze a tree where the knob can go, few dead stubs.
def analyse(ms,st):
    r=solve(ms,st); d,rev,n,e,path,D=r; H=ms[0].H
    def nb(u):
        h=u[0];o=[]
        for s in (1,-1):
            if 0<=h+s<H:
                op=[(m.up if s>0 else m.dn)[h].get(x) for m,x in zip(ms,u[1:])]
                if all(op): o+=[(h+s,)+t for t in itertools.product(*op)]
        return o
    bits=0;forks=0
    for i in range(1,len(path)-1):
        k=len(nb(path[i]))-1
        if k>1: forks+=1; bits+=math.log2(k)
    dead=sum(1 for v in D if len(nb(v))==1)
    # number of shortest routes
    cnt={path[0]:1}; order=sorted(D,key=D.get)
    for v in order[1:]: cnt[v]=sum(cnt[w] for w in nb(v) if D.get(w,-9)==D[v]-1)
    return dict(steps=d,turns=rev,positions=n,links=e,forks=forks,bits=round(bits,1),dead_ends=dead,shortest_routes=cnt[path[-1]])
if __name__=='__main__':
    N,W,H,T,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]); rng=random.Random(seed); t0=time.time(); best=None;bs=-9;cur=None;cs=-9
    def sc(ms):
        r=solve(ms,[0]*N)
        if r is None: return -1
        al=[alone(m,0) for m in ms]
        if any(a is None for a in al): return -1
        # want many turns together, few alone, and many positions off the route
        return r[1]*3+r[0]*.4-1.0*sum(max(0,a[1]-2) for a in al)*3+3*math.log2(max(1,r[2]/(r[0]+1)))
    while time.time()-t0<T:
        if cur is None or rng.random()<.0003: cur=[rnd(W,H,rng) for _ in range(N)]; cs=sc(cur)
        c=mutate(cur,rng); s=sc(c)
        if s>=cs-(.7 if rng.random()<.05 else 0): cur,cs=c,s
        if s>bs: best,bs=c,s
    print(f'N={N} W={W} H={H} seed {seed}:',analyse(best,[0]*N),'alone (steps,turns)',[alone(m,0) for m in best]); show(best)
