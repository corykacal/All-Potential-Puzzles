# All Rise. Second solver for the three and four knob plates. Run: python all_rise_check.py
# Independent check of three ALL RISE plates, cell by cell (sideways steps are explicit and free, bar steps cost 1).
import sys
from collections import deque
PL={}
PL['three knobs']='''
o  o  o  o     o--o--o  o     o  o  o--o
|  |  |  |           |  |     |  |  |  |
o--o--o  o     o--o  o  o     o--o  o  o
   |  |  |     |  |  |  |     |  |  |  |
o  o  o--o     o  o  o  o     o  o--o  o
|     |  |     |  |  |  |           |  |
o--o  o  o     o  o  o  o     o--o  o  o
|  |     |     |  |  |  |     |  |  |  |
o  o--o  o     o  o  o  o     o  o  o  o
|     |  |     |  |  |  |     |  |  |  |
o  o  o--o     o  o  o  o     o  o  o  o
|  |           |  |  |  |     |  |  |  |
o--o--o--o     o  o  o  o     o  o--o  o
|  |  |  |     |  |  |  |     |        |
o  o  o  o     o  o--o--o     o  o--o--o'''
PL['four knobs']='''
o  o  o     o  o  o     o  o  o     o--o  o
      |        |  |     |              |  |
o  o--o     o  o--o     o  o  o     o  o  o
|  |  |     |     |     |  |  |     |  |  |
o--o  o     o--o  o     o  o--o     o--o--o
|           |  |  |     |  |  |     |     |
o  o--o     o  o  o     o  o  o     o  o  o
|  |  |     |  |  |     |  |  |        |  |
o  o  o     o  o  o     o  o  o     o--o  o
|  |  |     |  |  |     |  |  |     |  |  |
o--o  o     o  o  o     o  o  o     o  o  o
      |     |  |  |     |  |  |     |  |  |
o--o  o     o  o  o     o--o  o     o  o  o
|  |  |     |  |  |           |     |  |  |
o  o  o     o  o  o     o--o  o     o  o--o
|  |  |     |  |  |     |  |  |     |
o  o--o     o  o--o     o  o--o     o--o--o'''
def parse(s):
    L=[l for l in s.split('\n') if l.strip()]; w=max(map(len,L)); L=[l.ljust(w) for l in L][::-1]; rows=L[::2]; mid=L[1::2]
    import re
    xs=[i for i,c in enumerate(rows[0]) if c=='o']; groups=[[xs[0]]]
    for a,b in zip(xs,xs[1:]): groups[-1].append(b) if b-a==3 else groups.append([b])
    H=len(rows); M=[]
    for g in groups: M.append(([[rows[h][g[i]+1]=='-' for i in range(len(g)-1)] for h in range(H)],[[mid[h][x]=='|' for x in g] for h in range(H-1)]))
    return M,H
for name,s in PL.items():
    M,H=parse(s); n=len(M); st=(0,)+(0,)*n; D={st:0}; par={st:None}; dq=deque([st]); end=None
    while dq:
        u=dq.popleft(); h=u[0]
        if h==H-1 and end is None: end=u; break
        for i in range(n):
            x=u[1+i]
            for y in (x-1,x+1):
                if 0<=y<=len(M[i][0][h]) and M[i][0][h][min(x,y)]:
                    v=u[:1+i]+(y,)+u[2+i:]
                    if v not in D or D[v]>D[u]: D[v]=D[u]; par[v]=u; dq.appendleft(v)
        for d in (1,-1):
            if 0<=h+d<H and all(M[i][1][min(h,h+d)][u[1+i]] for i in range(n)):
                v=(h+d,)+u[1:]
                if v not in D or D[v]>D[u]+1: D[v]=D[u]+1; par[v]=u; dq.append(v)
    path=[end]
    while par[path[-1]]: path.append(par[path[-1]])
    path=path[::-1]; out=[]; 
    for a,b in zip(path,path[1:]):
        if a[0]!=b[0]:
            d='up' if b[0]>a[0] else 'down'
            if out and out[-1][0]==d: out[-1][1]+=1
            else: out.append([d,1])
        else:
            i=[k for k in range(1,n+1) if a[k]!=b[k]][0]; t='ABCD'[i-1]+str(b[i]+1)
            if out and out[-1][0]=='k' and out[-1][1][0]==t[0]: out[-1][1]=t
            else: out.append(['k',t])
    runs=[o for o in out if o[0]!='k']; merged=[]
    for o in runs:
        if merged and merged[-1]==o[0]: pass
        else: merged.append(o[0])
    print(name,'levels',H,'bar steps',D[end],'turns of the bar',len(merged)-1); print('  ',' '.join((o[0]+' '+str(o[1])) if o[0]!='k' else o[1] for o in out))
