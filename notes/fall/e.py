# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path.insert(0,sys.argv[1]); from d import *
R=frozenset((x,0,z) for x,z in [(-1,-1),(-1,0),(0,-1),(0,0),(0,1),(0,2),(1,1),(1,2)])
h=((0,0,0),); f=((0,0,0),(0,0,1),(1,0,1))
nm={(0,0,0):"A",(-1,0,0):"B",(-1,0,-1):"C",(0,0,-1):"D"}
for m in ("must","touch","any"):
    T=latch(R,h,f,D3,m); print(m,{str(nm.get(s[0],s[0]))+str(s[1][2]):sorted(str(nm.get(c[0],c[0]))+str(c[1][2]) for c in T[s]) for s in T})
