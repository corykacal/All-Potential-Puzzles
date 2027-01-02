# Cageball from the rule: 2x2x2 box, porch beside the front lower right cell, 8 distinct chunks.
from collections import deque
cells=[(x,y,z) for z in (0,1) for y in (0,1) for x in (0,1)]+[(2,0,0)]
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def tips(s,slow):
    out=[]
    for d in D:
        t=list(s); g=t.index(-1)
        while True:
            c=tuple(cells[g][k]-d[k] for k in range(3))
            if c not in cells: break
            f=cells.index(c); t[g]=t[f]; t[f]=-1; g=f
            if slow: out.append(tuple(t))
        if not slow and tuple(t)!=s: out.append(tuple(t))
    return out
goal=tuple(range(8))+(-1,)
for slow in (0,1):
    seen={goal}; q=deque([goal]); rev={goal:[]}
    while q:
        s=q.popleft()
        for t in tips(s,slow):
            if t not in seen: seen.add(t); q.append(t); rev[t]=[]
            rev[t].append(s)
    d={goal:0}; q=deque([goal])
    while q:
        s=q.popleft()
        for t in rev[s]:
            if t not in d: d[t]=d[s]+1; q.append(t)
    print("slow" if slow else "full","reached",len(seen),"home from",len(d),"far",max(d.values()),"mean",sum(d.values())/len(d))
    if slow:
        import collections; print("slow shorter for",sum(d[s]<d0[s] for s in d), "max saving",max(d0[s]-d[s] for s in d))
    d0=d
