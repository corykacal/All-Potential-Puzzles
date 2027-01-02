from geo import *
from core import Kit
import time
T="0.0* 0.1 1.0 1.1* 1.2 / 0.0* 0.1 1.0 1.1* 2.1 / 0.0 0.1 1.0 1.1 2.2 / 0.0 1.0 2.0* 2.1 3.0 / 0.0 1.0 2.1 3.2 4.3 / 0.0 1.1 1.2 2.2 2.3"
P=[(tuple(c),frozenset(f)) for c,f in parse(T)]
w=Kit(C,S)
til,keys=w.tilings(P,True); print(len(til))
for t in til:
    l,left=w.peel(t,keys); print("peel",l,"left",left)
    for m,q,s0,i0 in t: print("  ",q,(s0,i0),keys[q])
good=[t for t in til if not w.peel(t,keys)[1]][0]
ch=channel(); B,CA,d=base()-ch,cap()-ch,dragon()
S_=[shard([(s+s0,i+i0) for s,i in keys[q][0]],ch) for m,q,s0,i0 in good]
print([len(s.decompose()) for s in S_],[round(s.volume()/1000,1) for s in S_])
cols=["sky","blue","sky","blue","white","sky"]
def lay(part,x,y,tilt=0,rot=0):
    """put a shard on the table, middle at x,y"""
    b=part.bounding_box(); c=[(b[k]+b[k+3])/2 for k in range(3)]
    a=math.degrees(math.atan2(part_center(part)[1],part_center(part)[0]))
    p=part.rotate([0,0,-a-90]); p=p.rotate([tilt,0,rot]); b=p.bounding_box()
    return p.translate([x-(b[0]+b[3])/2,y-(b[1]+b[4])/2,-b[2]])
def part_center(p):
    v=np.asarray(p.to_mesh().vert_properties)[:,:3]; return v.mean(0)
pos=[(-95,-20,0),(-55,-55,0),(55,-50,0),(95,-15,0),(-75,45,0),(70,45,0)]
start=[(B,"blue"),(lay(CA,150,40),"blue")]
start+=[(lay(s,x,y,-70,r),"sky") for s,(x,y,r) in zip(S_,pos)]
start+=[(d.translate([-140,30,-Z0+5]),"yellow")]
win=[(B,"blue"),(CA,"blue"),(d,"yellow")]+[(s,"sky") for s in S_]
pair("t2.png",start,win,draft=True,tilt=25)
pair("t3.png",win,[(B,"blue"),(CA,"blue"),(d,"yellow")]+[(s,c) for s,c in zip(S_,cols)],draft=True,tilt=12,yaw=60)
