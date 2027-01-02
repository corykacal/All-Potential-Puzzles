# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path[:0]=['lab',sys.argv[1]]
from mini import *
from classic_rod_boxes import BOXES
for name in ['rings3','rings5','spin','hanoi3','hanoi4','slide22','rush','wolf','bars']:
    b=BOXES[name](); n=len(b.plates); L=b.legal(); r=cover(L,n); m=len(b.rules)
    got,M,ill=implicates(L,n)
    U,ix=np.unique(M.T,axis=0,return_index=True)
    # packing: choose settings so that each implicate covers at most one
    p=milp(-np.ones(len(U)),constraints=LinearConstraint(csr_matrix(U.T.astype(float)),-np.inf,1),integrality=np.ones(len(U)),bounds=Bounds(0,1),options=dict(time_limit=30))
    w=sorted(int(ill[ix[i]]) for i in np.nonzero(p.x>.5)[0])
    print(name,m,len(r[0]),'witness',len(w),w if len(w)==m else '')
