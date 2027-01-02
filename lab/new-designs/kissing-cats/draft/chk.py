import sys; sys.argv=['x']
import model
from s2 import *
from ev2 import kissd
A=((1,23,90,76,1.4),(90,33,66)); B=((-1,25,150,40,1.4),(90,22,72)); st=(0,3,4,0,7,7)
for cl in (0.2,0.6,1.0,1.4):
    model.CL=cl; R=build(A,B); C,U=tables(R,48)
    for N in (8,16):
        cnt,dist,h,far,E=bfs(C,U,[0],N,48); print("gap",cl,"N",N,"pos",cnt,"deep",len(h)-1,"start",dist[enc([x*N//8 for x in st],N)],"kiss",kissd(C,U,N,48,[x*N//8 for x in st])[0],flush=True)
model.CL=.6; R=build(A,B); C,U=tables(R,48)
cnt,dist,h,far,E=bfs(C,U,[0],24,48); print("N24",cnt,len(h)-1,dist[enc([x*3 for x in st],24)])
