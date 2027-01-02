# Somersault. Solves the three example boards from the pit beside the door. Run: python somersault_check.py
# For a board: farthest start that sits in a pit right next to the door, so the player is one push from getting out but pointing the wrong way.
from collections import deque
import random
def roll(s,d):
    opp={'E':'W','W':'E','N':'S','S':'N'}
    if s==d:return 'D'
    if s=='D':return opp[d]
    if s==opp[d]:return 'U'
    if s=='U':return d
    return s
STEP={'E':(1,0),'W':(-1,0),'N':(0,1),'S':(0,-1)}
need={'.':0,'m':1,'r':2}
def solve(W,H,pads,shut,door,mid,name):
    def nb(s):
        c,l=s
        for d,(a,b) in STEP.items():
            x,y=c%W+a,c//W+b
            if not(0<=x<W and 0<=y<H):continue
            n=y*W+x
            if (min(c,n),max(c,n)) in shut:continue
            q=tuple(roll(k,d) for k in l);dn=2 if q[0]=='D' else 1 if mid and q[1]=='D' else 0
            if dn>=need[pads[n]]:yield n,q
    goals=[(door,('D',m)) for m in 'NESW'] if mid else [(door,('D',))]
    ds={g:0 for g in goals};pv={};q=deque(goals)
    while q:
        s=q.popleft()
        for t in nb(s):
            if t not in ds:ds[t]=ds[s]+1;pv[t]=s;q.append(t)
    adj=[c for c in range(W*H) if any((c%W+a,c//W+b)==(door%W,door//W) for a,b in STEP.values()) and (min(c,door),max(c,door)) not in shut]
    best=max((v,s) for s,v in ds.items() if s[0] in adj)
    v,s=best;path=[s]
    while path[-1] in pv:path.append(pv[path[-1]])
    print(name,'positions',len(ds),'farthest',max(ds.values()),'| best start next to the door',v,'rolls:',' '.join(str(c)+''.join(l) for c,l in path))
    print('   last pit before the door',path[-2],'start pit',s[0])
    random.seed(1);r=[]
    for _ in range(2000):
        z=s;p=None;k=0
        while not(z[0]==door and z[1][0]=='D'):
            m=list(nb(z));m2=[w for w in m if w!=p] or m;p,z=z,random.choice(m2);k+=1
        r.append(k)
    r.sort();print('   random play from there: median',r[1000],'rolls')
solve(3,3,".rr......",{(1,2),(4,5)},2,False,'3x3 long')
solve(3,3,".r.......",{(1,4)},1,False,'3x3 starter')
solve(4,4,".mrmm.......m...",{(9,10),(10,11),(4,5),(2,3),(3,7)},2,True,'4x4 three lengths')
