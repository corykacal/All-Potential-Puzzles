import sys
from latchkey import *
cases=[("along","in","none"),("along","out","none"),("back","in","none"),("back","out","none"),("across","in","none"),("across","in","back"),("across","out","none"),("across","out","frontover")]
def crit(way,state,walls,h,**kw): return critical(lambda mu:test(way,state,walls,h,mu,T=.35,**kw),lo=.05,hi=1.2,steps=6)
print("critical friction by push height above the plate FACE (the walls end at 5)",flush=True)
H=[6,10,14,18,22,28,37]
print("case |"," | ".join(map(str,H)))
for k in cases: print(*k,"|"," | ".join("%.2f"%crit(*k,h+3) for h in H),"%.0fs"%(time.time()-t0),flush=True)
