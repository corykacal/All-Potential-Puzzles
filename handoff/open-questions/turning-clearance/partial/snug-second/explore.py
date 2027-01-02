import sys
sys.path.insert(0,'/mnt/project-files/handoff/open-questions/turning-clearance/lab')
from crossbar_triangle import SNUG
lines=[l.ljust(27) for l in SNUG.splitlines()]
n=7
ok=[[[lines[b][10*F+a] in "@o-|" for b in range(n)] for a in range(n)] for F in range(3)]
# loops
for F in range(3):
    V=[(a,b) for a in range(0,7,2) for b in range(0,7,2)]
    E=[(a,b) for a in range(7) for b in range(7) if (a+b)%2==1 and ok[F][a][b]]
    par={v:v for v in V}
    def f(v):
        while par[v]!=v: v=par[v]
        return v
    cyc=0
    for a,b in E:
        u,w=((a-1,b),(a+1,b)) if a%2 else ((a,b-1),(a,b+1))
        if f(u)==f(w): cyc+=1; print(F,'loop closed by',(a,b))
        else: par[f(u)]=f(w)
    print(F,len(E),'edges, comps',len({f(v) for v in V}),'loops',cyc)
    sq=[(a,b) for a in (1,3,5) for b in (1,3,5) if all(ok[F][x][y] for x,y in((a-1,b),(a+1,b),(a,b-1),(a,b+1)))]
    print('unit squares',sq)
from collections import deque
def good(s):
    a0,b0,a1,b1,a2,b2=s
    return ok[0][a0][b1] and ok[1][a1][b2] and ok[2][a2][b0]
# maze F: first coord = stop of F (reading a_F), second = stop of F+1 read by its own finger b_{F+1}
def moves(s,rigid=False):
    for F in range(3):
        for d in (1,-1):
            for mode in ((1,1),) if rigid else ((1,1),(1,0),(0,1)):
                t=list(s); t[2*F]+=d*mode[0]; t[2*F+1]+=d*mode[1]
                if 0<=t[2*F]<n and 0<=t[2*F+1]<n: yield tuple(t)
def bfs(start,h,rigid=False):
    """states with lifts 0..h-1 ; returns dist dict, first time lift h"""
    D={start:0}; q=deque([start]); free=None; mx=0
    while q:
        s=q.popleft()
        for t in moves(s,rigid):
            if t in D: continue
            L=[t[0]-t[1],t[2]-t[3],t[4]-t[5]]
            if min(L)<0 or not good(t): continue
            if max(L)>=h:
                if free is None: free=D[s]+1
                continue
            D[t]=D[s]+1; q.append(t); mx=max(mx,*L)
    return D,free,mx
z=(0,)*6; o=(6,)*6
D,_,_=bfs(o,1,True); print('rigid play',D[z],len(D))
for h in range(1,8):
    D,fr,mx=bfs(o,h); D2,fr2,_=bfs(z,h)
    print('depth',h,'half stops: from out apart after',fr,'from closed',fr2,'max lift',mx,'loose way out->closed',D.get(z),'states',len(D))
