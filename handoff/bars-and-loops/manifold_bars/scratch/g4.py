import spectrum as S, sys
from five import *
import builtins
# stop as soon as chi=-6 is found: reuse the loop through a patched Counter
class C(collections.Counter):
    def __setitem__(self,k,v):
        super().__setitem__(k,v)
        if k!=('pinched',) and k[0]==-6:
            import inspect
            c=inspect.currentframe().f_back.f_locals.get('c')
            R={}
            for i,j in combinations(range(5),2):
                T={(p[i],p[j]) for p in c}; bad=[(a,b) for a in range(SZ[i]) for b in range(SZ[j]) if (a,b) not in T]
                if bad: R[i,j]=bad
            print('FOUND',SZ,len(c),R,flush=True); sys.exit()
SZ=[4,4,3,3,3]
class Coll: Counter=C
S.collections=Coll
S.main(SZ,400)
