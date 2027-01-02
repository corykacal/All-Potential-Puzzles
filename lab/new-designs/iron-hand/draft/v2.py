import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
import solve; from solve import *
full=frozenset(range(-6,7))
for P in(3,4):
  solve.P=P; solve.SIGNS={k:tuple(P-1 if x==3 else x for x in v[:4])+(v[4],) for k,v in SIGNS.items()} if P==3 else {k:v for k,v in solve.SIGNS.items()}
  for B in range(P-1):
    for X in("RLRL","LRLR","LRRL","RLLR","RLRR","RRLL","LLRR"):
      r,c=legs(([full]*3,X,B)); print(P,B,X,[r["rock","paper"],r["rock","scissors"],r["scissors","paper"]],c)
  solve.SIGNS=dict(rock=(0,0,0,0,1),scissors=(3,3,0,0,1),paper=(3,3,3,3,0),thumb_up=(0,0,0,0,0),point=(3,0,0,0,1),horns=(3,0,0,3,1),three=(3,3,3,0,0),ok=(0,3,3,3,0),pinky=(0,0,0,3,1),call=(0,0,0,3,0))
