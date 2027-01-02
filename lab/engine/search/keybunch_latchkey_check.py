# Key Bunch and Latchkey. Second solver for three example designs. Run: python keybunch_latchkey_check.py
# independent checks, written separately from the C++ searches
from collections import deque
def bfs(s,moves,win):
    D={s:0};q=deque([s]);best=None
    while q:
        u=q.popleft()
        if win(u):
            if best is None:best=D[u]
            continue
        for v in moves(u):
            if v not in D:D[v]=D[u]+1;q.append(v)
    return best,sum(1 for u in D if not win(u))
def keys(fn):
    L=open(fn).read().split('\n');K=[[tuple(map(int,w.split('-'))) for w in l.split(',')] for l in L[1:4]];n=len(K[0])
    def heights(i,s):return None if s>=n else set(range(K[i][s][0],K[i][s][1]+1))   # ring heights key i allows at stop s, None when it has left
    def moves(u):
        for i in range(3):
            rest=set(range(9))
            for j in range(3):
                if j!=i:rest&=heights(j,u[j])
            for e in (-1,1):
                s=u[i]
                while 0<=s+e<=n and (rest&heights(i,s)&(heights(i,s+e) if s+e<n else rest)):
                    s+=e;v=list(u);v[i]=s;yield tuple(v)
                    if s==n:break
    return bfs((0,0,0),moves,lambda u:n in u)
print('key bunch medium',keys('data/keybunch_23.txt'),' hard',keys('data/keybunch_46.txt'))
def plate(fn,start,exit):
    rows=[l.split() for l in open(fn).read().strip().split('\n')];rows=rows[::-1];N=len(rows);g=lambda x,y:rows[y][x] if 0<=x<N and 0<=y<N else '.'
    DIR={'N':(0,1),'E':(1,0),'S':(0,-1),'W':(-1,0)};order='NESW';slot=lambda x,y:g(x,y) in '+SE'
    bad={'out':'b#','in':'f#'};free=lambda f,x,y:g(x,y) not in bad[f]
    S=[(x,y) for y in range(N) for x in range(N) if g(x,y)=='S'][0];E=[(x,y) for y in range(N) for x in range(N) if g(x,y)=='E'][0]
    def moves(u):
        x,y,d,f=u;ax,ay=DIR[d];o='in' if f=='out' else 'out'
        if free(o,x+ax,y+ay):yield (x,y,d,o)
        for t in (1,3):
            d2=order[(order.index(d)+t)%4];bx,by=DIR[d2]
            if free(f,x+bx,y+by) and free(f,x+ax+bx,y+ay+by):yield (x,y,d2,f)
        for k in order:
            kx,ky=DIR[k];cx,cy=x+kx,y+ky
            while slot(cx,cy) and free(f,cx+ax,cy+ay):yield (cx,cy,d,f);cx+=kx;cy+=ky
    return bfs((S[0],S[1],start,'out'),moves,lambda u:u==(E[0],E[1],exit,'out'))
print('latchkey example',plate('data/latchkey_36.txt','W','N'))
