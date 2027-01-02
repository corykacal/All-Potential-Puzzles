import sys,time,itertools
sys.path.insert(0,'lab')
import exact_travel_check as e
t=time.perf_counter()
n=6
cells=[c for c in itertools.product(range(5),repeat=n) if not all(x in(1,2,3) for x in c)]
print(len(cells),time.perf_counter()-t)
faces=lambda c:[c[:i]+(v,)+c[i+1:] for i in range(n) for v in e.sides(c[i])]
print(e.betti(cells,faces,lambda c:sum(x%2 for x in c)),time.perf_counter()-t)
# negative: full cube must be a point, and dropping nothing must not look like a sphere
full=list(itertools.product(range(5),repeat=4))
n=4
print(e.betti(full,faces,lambda c:sum(x%2 for x in c)))
calls=0
o=e.heapq.heappush
def p(*a):
    global calls; calls+=1; return o(*a)
e.heapq.heappush=p
e.run_spheres(); print('pushes',calls,time.perf_counter()-t)
