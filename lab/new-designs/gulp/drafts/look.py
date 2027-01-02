import sys; sys.path.insert(0,".."); from solve import *
b=Box()
for i in (56489,1419,106685,105905,162448,150054,116626):
    print(i); print(show(b.masks(i))); print("cups",[(x,y,z) for x in range(5) for y in range(3) for z in range(2) if int(b.C[i])&bit(x,y,z)])
