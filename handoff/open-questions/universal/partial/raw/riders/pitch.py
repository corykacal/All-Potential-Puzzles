import sys
sys.path.insert(0,'/root/work/riders/rp/lab')
from riding_pieces import *
def solids1(k):
    wide=k-1
    plate=box((-1,wide+1),(-1,4),(1,1))-box((0,wide),(0,0),(1,1))-box((0,wide),(3,3),(1,1))
    def rider(y): return box((0,0),(y,y),(0,2))|box((0,0),(y-1,y+1),(2,2))
    hollow=(box((-1,wide+1),(-1,5),(1,1))|box((0,wide),(-1,5),(2,2))|box((0,wide),(1,1),(0,0))|box((0,wide),(3,3),(0,0)))
    parts={}
    for j in range(k):
        x=(j,j)
        parts["x",j]=box(x,(0,0),(-3,0))|box(x,(4,4),(-3,0))|box(x,(0,4),(-3,-3))|box(x,(2,2),(-9,-3))
        hollow|=box(x,(0,0),(-4,0))|box(x,(4,4),(-4,0))|box(x,(0,4),(-4,-3))|box(x,(2,2),(-6,-3))
    parts["h",0],parts["h",1],parts["h",2]=plate,rider(0),rider(3)
    parts["housing"]=box((-3,wide+3),(-3,7),(-6,4))-hollow
    return parts
for k in(3,4):
    m=hands(k); parts=solids1(k); names=[("x",j) for j in range(k)]+[("h",h) for h in range(3)]
    print(k,test_solids(m,parts,names,lambda p,k=k:hand_state(k,p)), all(map(joined,parts.values())), betti(m.poses()),flush=True)
    walls,at=layers(parts,names,(-2,2),hand_state(k,(1,)+(0,)*(k+2)))
    print(all(map(joined,walls)) and drops([walls[0]]+[at["x",j] for j in range(k)]+[walls[1]]+[at["h",h] for h in range(3)]+[walls[2]]))
