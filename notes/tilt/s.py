# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path.insert(0,"lab")
from tilt_rods import *
import random
n=3
allp=list(product((False,True),repeat=3))
def clause(z,perm): return tuple((i, not z[i]) for i in perm)
def legal_from(bad): return lambda x: x not in bad
half=3
found={}
for rise in range(1,7):
    cheat=None
    for bad in combinations(allp,4):
        # the heavy letter is the third one, try the same order for all
        for perm in ((0,1,2),(0,2,1),(1,2,0)):
            rules=[clause(z,perm) for z in bad]
            for x in allp:
                if x in bad: continue
                got=slopes_reach(3,rules,half,rise,x,SQUARE_LOADS)
                want=set(distances(3,legal_from(bad),x))
                if got!=want: cheat=(bad,perm,x,got-want,want-got); break
            if cheat: break
        if cheat: break
    print(rise,"of",2*half,cheat)
