from crossbar_triangle_limits import *
import time
n,ok=read_mazes(SNUG)
assert draw(ok,n)==SNUG, draw(ok,n)
t=time.time(); print(literal_check(ok,n), time.time()-t)
print([loops(x) for x in ok])
w=without_loops(ok,n,(6,)*6,(0,)*6); print(len(w),[c for c,_ in w])
print(draw(w[0][1],n)); print(literal_check(w[0][1],n))
