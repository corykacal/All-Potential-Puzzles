import sys
from birdcage import *
sc=scene(rings=())
for e in(5,10): print("no grooves, straight up, %d mm off: critical %.2f"%(e,critical(lambda mu:lift(sc,mu,(e,0,98),T=.13)[0],steps=4,hi=1.25)),flush=True)
sc=scene(c=.2)
for e in(5,10): print("as built, gap .2, straight up, %d mm off: critical %.2f"%(e,critical(lambda mu:lift(sc,mu,(e,0,98),T=.13)[0],steps=4,hi=1.25)),flush=True)
