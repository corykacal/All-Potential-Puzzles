from cg import *
show(solve(4,[direct(0,1,1),direct(2,3,1)]))
show(solve(5,[direct(0,1,1),direct(2,3,1),free(3)]))
show(solve(5,[direct(0,1,1),direct(2,3,1),free(4,False)]))
for n in (1,2,3): show(solve(6,[direct(0,1,n),direct(2,3,n),direct(4,5,n)]))
for n in (1,2): show(solve(8,[direct(0,1,n),direct(2,3,n),direct(4,5,n),direct(6,7,n)],Ymax=2))
