import itertools,random
from puzzle_layers import *
for n in range(2,7):
    print("slider",n,loop_lengths(slider(n,False)),loop_lengths(slider(n,True)),needs_latch(slider(n,False)),needs_latch(slider(n,True)))
print("ratchet",loop_lengths(ratchet(6)),needs_latch(ratchet(6)))
print("lock",loop_lengths(code_lock((0,1,1,2),3)),needs_latch(code_lock((0,1,1,2),3)))
# tilt boards
for w,h in [(2,2),(3,2),(3,3),(4,3),(4,4)]:
    from collections import Counter
    res=Counter(); first=None; nl=Counter()
    cells=[(x,y) for x in range(w) for y in range(h)]
    for r in range(0,len(cells)-1):
        if (w,h)==(4,4) and r>4: break
        for walls in itertools.combinations(cells,r):
            m,c=tilt_board(w,h,set(walls))
            L=loop_lengths(m)
            key=tuple(sorted(L))
            res[key]+=1
            nl[bool(needs_latch(m))]+=1
            if key!=(1,) and first is None: first=(walls,key)
    print(w,h,dict(res),first,dict(nl),flush=True)
