import sys
from math import comb
sys.path.insert(0,'lab')
import exact_travel_check as e
for size in ((1,1,1),(2,1,1),(2,2,1),(2,2,2),(3,2,2),(3,3,2),(1,1,1,1),(2,2,1,1)):
    n=len(size)
    Q={c for c in e.grid_cubes(size) if c[1]!=(1<<n)-1}
    b=e.shapes(Q,size)
    want={}
    for m in range(0,min(size)+1):
        p=1
        for k in size: p*=comb(k,m)
        want[m*(n-2)]=p
    print(size,b,want)
