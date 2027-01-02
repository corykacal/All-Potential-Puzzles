import sys; sys.path.insert(0,'/tmp/w/solidloops')
from test_solid_box_loops import *
import time
a,b,c=0,1,2
for N,F in [(1,[]),(2,[]),(1,[((a,1),)]),(2,[((a,1),(b,1))]),(3,[((a,1),(b,1),(c,1))]),(3,[((a,1),(b,1),(c,1)),((a,0),(b,0),(c,0))])]:
    t=time.time()
    H,P=solids(N,F)
    pl,L=arrangements(H,P)
    cells,cor=full_space(L,len(P))
    print(N,F,'places',[len(p) for p in pl],pl if N+len(F)<=2 else '', 'legal',len(L),'cells',len(cells), betti(cells,boundary,cell_dim), space_loops(cells,cor),'puzzle',betti(cube_cells(puzzle(N,F)),cube_boundary,lambda w:w.count('*')),cube_loops(puzzle(N,F)), round(time.time()-t,2))
