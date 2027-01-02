from puzzle_layers import *
# find the sequence that swaps two places
from collections import deque
for (w,h,walls) in [(4,3,{(0,0),(1,2),(3,1)})]:
    maps,cells=tilt_board(w,h,walls)
    names="RLDU"
    best=None
    n=len(cells)
    for x in range(n):
        for y in range(x):
            q=deque([((x,y),"")]);seen={(x,y)}
            while q:
                (a,b),wd=q.popleft()
                if (a,b)==(y,x): 
                    if best is None or len(wd)<len(best[0]): best=(wd,cells[x],cells[y])
                    break
                for nm,m in zip(names,maps):
                    c=(m[a],m[b])
                    if c[0]!=c[1] and c not in seen: seen.add(c);q.append((c,wd+nm))
    print(best)
    for yy in range(h): print("".join("#" if (xx,yy) in walls else "." for xx in range(w)))
