"""Random three-link arms: Betti numbers of the complexes of fold_tip_over.md against a triangulated sphere of directions. Argument: random seed. Runs 50 seconds. Seed 1 gave 160 arms and no disagreement. Run from the folder that contains lab."""
import sys,time,random; sys.path.insert(0,'.')
from lab.fold_tip_over import *
rng=random.Random(int(sys.argv[1])); t0=time.time()
from collections import Counter
seen=Counter(); bad=0;late=0
while time.time()-t0<50:
    L=[rng.uniform(.1,1) for _ in range(3)]; a=rng.uniform(.1,1.5); b=rng.uniform(pi/2,3.1)
    if rng.random()<.5:
        if not 2*max(L)>a: continue
        T=tip_times(L,a)
        if any(x is not None and abs(x-b)<.03 for x in T.values()) or any(abs(least_drop([L[i] for i in s],b)-a)<.01 for s in T): continue
        want=trim(betti(set(signed(T,b))),3); got=trim(direction_betti(3,tip_clear(L,a),b,40),3)
        seen['T',want]+=1
    else:
        if not L[2]<a<L[2]+L[1]: continue
        T=whole_times(L,a)
        if any(x is not None and abs(x-b)<.03 for d in T for x in d.values()): continue
        cells=whole_model(T,b)
        want=trim(betti(cells),3) if cells else (0,0,0); got=trim(direction_betti(3,whole_clear(L,a),b,40),3)
        seen['H',want]+=1
    if want!=got: bad+=1; print(L,a,b,want,got,T)
print(bad,sum(seen.values()),seen)
