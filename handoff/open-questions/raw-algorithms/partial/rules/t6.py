import pickle, itertools
from rule_kinds import *
K = pickle.load(open('p4closure.pkl','rb'))
def neg(r, S):
    n,m=r; mask=sum(1<<i for i in S)
    return (n, sum(1<<(p^mask) for p in members(r)))
P4 = rel(3,[(0,0,0),(1,0,0),(1,1,0),(1,1,1),(0,1,1)])
for k in range(4):
    for S in itertools.combinations(range(3),k):
        v = canon(neg(P4,S)); print(S, v, v in K)
