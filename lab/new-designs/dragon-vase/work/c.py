import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
from sketch_it import *
allp={**SHARD,"base":BASE,"neck":NECK,"dragon":DRAGON}; n=list(allp)
for k,a in enumerate(n):
    for b in n[k+1:]:
        x=allp[a]^allp[b]
        if x.volume()>.5: bb=x.bounding_box(); print(a,b,round(x.volume(),1),[round(v,1) for v in bb], [round(math.hypot(*v[:2]),1) for v in np.asarray(x.to_mesh().vert_properties)[:4]])
for q in SHARD: b=flat(q,0,0).bounding_box(); print(q,[round(b[k+3]-b[k]) for k in range(3)])
ok=[t for t in w.tilings(P,False)[0] if not w.peel(t,K2)[1]]
print(len(ok))
