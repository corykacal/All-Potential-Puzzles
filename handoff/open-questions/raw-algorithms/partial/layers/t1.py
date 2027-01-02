import time,itertools,random
from puzzle_layers import *
for name,make in PUZZLES:
    gens,n=make(); t=time.time(); Group(gens,n); t1=time.time(); tower(gens,n); print(f"{name:40} {n:4} {t1-t:6.1f} {time.time()-t1:6.1f}")
