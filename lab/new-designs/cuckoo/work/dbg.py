import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
from solve import *
def dist(side,y,deg,W):
    q=affinity.rotate(Point(side*X,y),deg,origin=(0,0)); return min((g.distance(q)-w-PEG,i) for i,g,w in W)
full=dict(marks={1:list(range(1,11)),2:list(range(1,12)),3:list(range(12))},arcs={1:list(range(1,12)),2:list(range(12))})
# rest clearance, worst over all walls in a full board
W=walls(full)
for side in(-1,1):
    for l in(1,2,3):
        r=min(dist(side,Y[l],0+30*h,W) for h in range(12)); print('rest',side,l,r)
# pass through with own mark absent: remaining walls clearance during click
M,A=BOARD['marks'],BOARD['arcs']; W=walls()
bad=0
for side in(-1,1):
    k=(kL,kR)[side>0]; q=(qL,qR)[side>0]
    for h in range(12):
        for l in(1,2,3):
            m=min(dist(side,Y[l],30*h+d,W) for d in range(0,31,1)); legal=(k[l]-h)%12 not in M[l]
            if legal!=(m[0]>0): print('click',side,h,l,legal,m); bad+=1
        for l in(1,2):
            m=min(dist(side,Y[l]+t*(Y[l+1]-Y[l]),30*h,W) for t in np.linspace(0,1,30)); legal=(q[l]-h)%12 not in A[l]
            if legal!=(m[0]>0): print('lane',side,h,l,legal,m); bad+=1
print('bad',bad)
for p in(-SWING,0,SWING):
  for side in(-1,1):
    for l in(1,2,3):
      L=PIV[1]-YB;c=Point(-L*math.sin(math.radians(p)),PIV[1]-L*math.cos(math.radians(p)));y=Y[l];r=rect(side*X-HW,y+BOT,side*X+HW,y+BOT+HH).buffer(-3).buffer(3);print('bob','RCL'[p//SWING+1],side,l,round(r.distance(c)-RB,1),end='; ')
