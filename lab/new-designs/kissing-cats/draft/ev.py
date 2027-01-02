import sys,pickle
from s2 import *
def kissd(C,U,N,F,start):
    src=[s for s in range(N**6) if s%N==0 and s//N**3%N==0 and s//N%N==0 and s//N**4%N==0]
    src=[s for s in src if legal(C,U,dec(s,N),F//N)]
    cnt,dist,h,far,E=bfs(C,U,src,N,F); return int(dist[enc(start,N)]),len(h)-1
c=[]
for sd in (21,23,1,11,13):
    for b in pickle.load(open("best_%d.pkl"%sd,"rb"))[:8]:
        if b[2:4] not in [x[2:4] for x in c]: c.append(b)
for b in sorted(c,key=lambda b:-b[0]):
    r=score(b[2],b[3])
    if not r: print("dead",b[2:4]); continue
    C,U=tables(build(b[2],b[3]),F)
    print(r[:4],b[2:4],"kiss+heart only:",kissd(C,U,N,F,r[3]))
