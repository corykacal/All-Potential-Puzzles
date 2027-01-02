import sys, time; sys.path.insert(0,'handoff/open-questions/counterexamples/partial/geometry')
from selector import *
cases = {
 'unit x': (1, [[(0,1)]]),
 'x or y': (2, [[(0,1),(1,1)]]),
 'x or y or z': (3, [[(0,1),(1,1),(2,1)]]),
 'x or not x (tautology)': (1, [[(0,1),(0,-1)]]),
 'x or x (repeat)': (1, [[(0,1),(0,1)]]),
 'x or not x or y': (2, [[(0,1),(0,-1),(1,1)]]),
 'x or x or y': (2, [[(0,1),(0,1),(1,1)]]),
 'exactly one of 3 (cam bank like)': (3, [[(0,1),(1,1),(2,1)],[(0,-1),(1,-1)],[(0,-1),(2,-1)],[(1,-1),(2,-1)]]),
 'x or y, not x or not y': (2, [[(0,1),(1,1)],[(0,-1),(1,-1)]]),
}
for name,(n,pl) in cases.items():
    t=time.time(); r = compare(n,pl); print(name, r, round(time.time()-t,2))
