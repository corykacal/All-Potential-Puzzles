import sys; sys.path.insert(0,'/tmp/w/solidloops')
from test_solid_box_loops import *
import time, random
random.seed(5)
lits=[(i,b) for i in range(3) for b in (0,1)]
t=time.time()
def check(N,F):
    H,P=solids(N,F)
    pl,L=arrangements(H,P)
    R=puzzle(N,F)
    for i,p in enumerate(pl):
        if i<N: assert p==[(0,0,0),(0,1,0)],(F,p)
        elif F[i-N]==(): assert p==[]
        else: assert p==[(0,0,0),(0,0,1),(1,0,0),(1,0,1)],(F,p)
    proj=sorted({tuple(d[1] for d in a[:N]) for a in L})
    assert proj==R,(F,proj,R)
    if not L: return None
    cells,cor=full_space(L,len(P))
    g=space_loops(cells,cor); h=cube_loops(R)
    bb=betti(cells,boundary,cell_dim); b2=betti(cube_cells(R),cube_boundary,lambda w:w.count('*'))
    while bb and bb[-1]==0: bb.pop()
    while b2 and b2[-1]==0: b2.pop()
    assert g==h and bb==b2,(N,F,g,h,bb,b2)
    return tuple(g)
from collections import Counter
C=Counter(); n=0
for N in (1,2,3):
    ls=[l for l in lits if l[0]<N]
    for k in range(0,4):
        for c in itertools.product(ls,repeat=k):
            C[N,1,check(N,[c])]+=1; n+=1
print(n,time.time()-t,C)
for N in (1,2,3):
    ls=[l for l in lits if l[0]<N]
    sets=[c for k in range(1,4) for c in itertools.combinations(ls,k)]
    for c,d in itertools.combinations_with_replacement(sets,2):
        c=random.sample(c,len(c)); d=random.sample(d,len(d))
        C[N,2,check(N,[tuple(c),tuple(d)])]+=1; n+=1
print(n,time.time()-t); 
for k,v in sorted(C.items(),key=repr): print(k,v)
