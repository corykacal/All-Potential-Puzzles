import sys,pickle
from s2 import *
def kissd(C,U,N,F,start):
    src=[s for s in range(N**6) if s%N==0 and s//N**3%N==0 and s//N%N==0 and s//N**4%N==0]
    src=[s for s in src if legal(C,U,dec(s,N),F//N)]
    cnt,dist,h,far,E=bfs(C,U,src,N,F); return int(dist[enc(start,N)]),len(h)-1
c=[]
