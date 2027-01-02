import sys; sys.path.insert(0,'handoff/open-questions/counterexamples/partial/geometry')
from cells import *
T = polygon([(0,0),(8,0),(0,8)], [(1,1,6),(1,0,2),(0,1,2)])
from collections import Counter
print(Counter(T.dim))
print(betti([T], [(i,) for i in range(len(T))]))
C = circle(2, [0,1,Fr(1,2),Fr(3,2)])
print(Counter(C.dim), betti([C],[(i,) for i in range(len(C))]))
print(betti([C,C],[(i,j) for i in range(len(C)) for j in range(len(C))]))
