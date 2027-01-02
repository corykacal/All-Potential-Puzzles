import sys
from turns import *
def chamber(L,W,H,th=5000):
    o=(L+th,W+th,H+th)
    b=[]
    for a,h in enumerate((L,W,H)):
        for s in (0,1):
            lo=[-x for x in o]; hi=list(o)
            if s: lo[a]=h
            else: hi[a]=-h
            b.append(lo+hi)
    return b
def spindle(H,a=10000,b=2000,L=15000,W=8000,tol=.2):
    return dict(parts=[dict(name="Chamber",fixed=True,boxes=chamber(L,W,H)),
      dict(name="Spindle",pieces=[[[a,0,0],[-a,0,0],[0,b,0],[0,-b,0],[0,0,b],[0,0,-b]]])],
      turn=dict(full=["Spindle"],room={"Spindle":[[-L]*1+[-W,-H],[L,W,H]]}),
      goal=dict(chart={"Spindle":3},tilt={"Spindle":[[-tol]*3,[tol]*3]}))
if __name__=="__main__":
  for h in map(float,sys.argv[1:]):
    r=solve(spindle(int(h*1000)),seconds=200,cells=2000000,check=True,verbose=True)
    print(h,short(r),flush=True)
