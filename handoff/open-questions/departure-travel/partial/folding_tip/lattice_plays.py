"""Components of all timed lattice plays of two-link arms under both rules. Argument: steps per half turn (4 takes 3 seconds, 6 several minutes). Run from the folder that contains lab."""
import sys,time; sys.path.insert(0,'.')
from lab.fold_tip_over import *
P=int(sys.argv[1]); t=time.time()
for L,a in (((1,.7),1.1),((1,.7),.99),((.7,.9),1.1)):
    for name,rule in (('T',tip_clear),('H',whole_clear)):
        for b in range(1,P+1):
            r=lattice_plays(rule(L,a),P,3,P/2,b)
            print(name,L,a,b,round(b*pi/P,3),r,direction_betti(2,rule(L,a),b*pi/P,400) if b<P else '',round(time.time()-t,1),flush=True)
