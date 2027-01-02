import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
import solve; from solve import *
from itertools import product
full=frozenset(range(-6,7))
for P,B in((4,1),(5,1),(5,2)):
  solve.P=P
  for X in ("RLRL","LRLR","RLLR"):
   for th in (0,1):
    C=([full]*3,X,B); src=[(0,0,0,0,g,th) for g in range(5)]
    d=dist_from(src,C) if th else None
    if d is None:
        from collections import deque
        d={s:0 for s in src}; q=deque(src)
        while q:
            s=q.popleft()
            for l,u in moves(s,C,False):
                if u not in d: d[u]=d[s]+1;q.append(u)
    rel=min((v for s,v in d.items() if min(s[:4])>B),default=None)
    sg=lambda *a:min((v for s,v in d.items() if s[:4]==tuple((P-1)*x for x in a)),default=None)
    print(P,B,X,"thumb" if th else "no thumb","release",rel,"open",sg(1,1,1,1),"peace",sg(1,1,0,0),"horns",sg(1,0,0,1),"point",sg(1,0,0,0),"states",len(d),"deepest",max(d.values()))
