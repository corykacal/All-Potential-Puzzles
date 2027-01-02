# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys,time; sys.path.insert(0,'lab')
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
from itertools import combinations, product
from classic_rod_boxes import *
def implicates(legal,n,w=3):
    L=np.array(sorted(legal)); A=np.arange(1<<n); ill=np.ones(1<<n,bool); ill[L]=False
    got=[];cols=[]
    for k in range(1,w+1):
        for I in combinations(range(n),k):
            for V in product((0,1),repeat=k):
                c=dict(zip(I,V))
                if any(all(c.get(i)==v for i,v in g) for g in got): continue
                bad=np.ones(len(L),bool)
                for i,v in zip(I,V): bad&=(L>>i&1)!=v
                if bad.any(): continue
                b=np.ones(1<<n,bool)
                for i,v in zip(I,V): b&=(A>>i&1)!=v
                got.append(tuple(zip(I,V))); cols.append(b)
    M=np.array(cols)[:,ill] if cols else np.zeros((0,ill.sum()),bool)
    return got,M,A[ill]
def cover(legal,n,t=60,w=3):
    got,M,ill=implicates(legal,n,w)
    if len(got)==0 or not M.any(0).all(): return None
    U=np.unique(M.T,axis=0)   # distinct rows
    r=milp(np.ones(len(got)),constraints=LinearConstraint(csr_matrix(U.astype(float)),1,np.inf),integrality=np.ones(len(got)),bounds=Bounds(0,1),options=dict(time_limit=t))
    return [got[i] for i in np.nonzero(r.x>.5)[0]], r.mip_dual_bound, len(got)
def show(rules,names): return [" ".join(("" if v else "-")+names[i] for i,v in r) for r in rules]
if __name__=="__main__":
    for b in [rings(3,'r3'),rings(5,'r5'),hanoi(3),slide22(),rings(7,'r7'),hanoi(4)]:
        t=time.time(); r=cover(b.legal(),len(b.plates)); 
        print(b.name,len(b.rules),'->',len(r[0]),'bound',r[1],'implicates',r[2],round(time.time()-t,1),flush=True)
        if len(r[0])<len(b.rules): print(show(r[0],b.plates))
