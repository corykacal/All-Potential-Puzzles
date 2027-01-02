import time, pickle
from rule_kinds import *
def show(r):
    n=r[0]; return ' '.join(''.join(str(p>>i&1) for i in range(n)) for p in members(r))
reps = [r for r in small_relations(3) if r[0]==3 and not componentwise_bijunctive(r)]
print(len(reps))
direct=[]; t=time.time()
for R in reps:
    res = search([R,OR,NAND,IMP], OR3, hidden=2, limit=100000)
    ok = res and res!='limit'
    print(R, show(R), 'OF' if or_free(R) else '', 'NF' if nand_free(R) else '', ok if res!='limit' else 'limit', flush=True)
    if ok: direct.append(R)
print(len(direct), time.time()-t)
pickle.dump(direct, open('direct.pkl','wb'))
