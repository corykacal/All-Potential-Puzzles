import time, pickle
from rule_kinds import *
K = pickle.load(open('p4closure.pkl','rb'))
NAE = rel(3,[p for p in range(8) if p not in (0,7)])
# use only non-cwb relations plus 2-clauses to keep the generator set small
nc = [r for r in K if not componentwise_bijunctive(r)]
base = nc + [OR, NAND, IMP]
for tgt in [NAE, OR3]:
    t=time.time(); r = search(base, tgt, hidden=3, limit=2000000); print(tgt, r, time.time()-t, flush=True)
