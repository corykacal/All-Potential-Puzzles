import sys; sys.path.insert(0,'lab')
import riding_pieces as r
from collections import deque
m=r.teams(5)
poses=set(m.poses()); k=5
def nb(p):
    for i in range(len(p)):
        for d in (-1,1):
            q=p[:i]+(p[i]+d,)+p[i+1:]
            if q in poses: yield q
single=[p for p in poses if sum(p[:5])==1]
res=[]
for a in single:
    dist={a:0}; cnt={a:1}; par={a:None}; Q=deque([a])
    while Q:
        p=Q.popleft()
        for q in nb(p):
            if q not in dist: dist[q]=dist[p]+1; cnt[q]=0; par[q]=p; Q.append(q)
            if dist[q]==dist[p]+1: cnt[q]+=cnt[p]
    for j in range(5):
        goal=[b for b in single if b[j]==1]
        dm=min(dist[b] for b in goal)
        c=sum(cnt[b] for b in goal if dist[b]==dm)
        b=[b for b in goal if dist[b]==dm][0]
        path=[]; x=b
        while x: path.append(x); x=par[x]
        res.append((dm,c,a,j,path[::-1]))
res.sort(key=lambda t:(-t[0],t[1]))
print(m.names)
for t in res[:12]: print(t[0],t[1],t[2],'goal only',t[3]+1,t[4] if t[1]<=2 else '')
