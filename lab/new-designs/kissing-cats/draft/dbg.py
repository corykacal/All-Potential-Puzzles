import sys; sys.argv=['x','1','1']
from s2 import *
R=build(((1,27,60,68,1.4),None),((1,27,60,68,1.4),None))
C,U=tables(R,48)
print([bool(U[i,0]) for i in range(6)]); print(C[:,:,0,0])
