import time, pickle
from rule_kinds import *
P4 = rel(3,[(0,0,0),(1,0,0),(1,1,0),(1,1,1),(0,1,1)])
st, K = closure([P4,OR,NAND])
pickle.dump(K, open('p4closure.pkl','wb'))
def show(r):
    n=r[0]; return ' '.join(''.join(str(p>>i&1) for i in range(n)) for p in members(r))
nc = [r for r in K if not componentwise_bijunctive(r)]
print(len(K), 'non-cwb:', len(nc))
for r in sorted(nc): print(r, show(r), 'OF' if or_free(r) else '', 'NF' if nand_free(r) else '')
props = set.intersection(*(set(profile(r)) for r in K)); print(props)
