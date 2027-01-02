import sys,time
sys.path.insert(0,'raw/single_meter/lab')
from test_planar_mergers import *
rng=Random(8); T=0
for k in range(500):
    p=random_diagram(rng,3,rng.randint(1,4)); ws=list(p.walks())
    slots=max((len(w)+1 for w,_ in ws),default=1)
    if len(ws)>12 or slots>5: continue
    t=time.time(); W=Words(p,[5,5,5,4,3][slots-1]); d=time.time()-t; T+=d
    if d>1: print(k,len(ws),slots,len(W.parent),round(d,1),flush=True)
print(T)
