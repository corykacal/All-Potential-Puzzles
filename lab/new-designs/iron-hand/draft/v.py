import sys; sys.path.insert(0,".."); sys.path.insert(0,".")
from solve import *
import itertools, solve
full=frozenset(range(-3,4)); res=[]
fam={"all":full,"0±3":frozenset([-3,0,3]),"-3..0":frozenset([-3,-2,-1,0]),"odd+0":frozenset([-3,-1,0,1,3]),"-1..1":frozenset([-1,0,1]),"no0":frozenset([-3,-2,-1,1,2,3]),"-2..2":frozenset(range(-2,3)),"0,1,3":frozenset([0,1,3]),"0,3":frozenset([0,3]),"-3,0":frozenset([-3,0])}
for k in fam:
  for X in itertools.product("LR",repeat=4):
    for B in(1,0):
      q=legs(([fam[k]]*3,X,B))
      if q:
        r=q[0]; v=[r["rock","paper"],r["rock","scissors"],r["scissors","paper"]]
        if max(v)<900: res.append((min(v)*.5+v[0],v,q[1],k,"".join(X),B))
res.sort(key=lambda x:-x[0]); seen={}
for x in res:
    if seen.setdefault(x[3],0)<3: seen[x[3]]+=1; print(x)
