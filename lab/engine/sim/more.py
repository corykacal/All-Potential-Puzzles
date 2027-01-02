import sys
from flip import *
sc=flipscene()
for r,off,k in((40,8,0),(35,20,1),(30,30,1),(25,33,1),(20,36,1),(12,40,2)): print("FLIP finger %d mm from the axle line, %d from the cut: critical %.2f"%(r,off,critical(lambda mu:flip(sc,mu,k=k,r=r,off=off,T=.08)[0],steps=4,hi=1.25)),"%.0fs"%(time.time()-t0),flush=True)
