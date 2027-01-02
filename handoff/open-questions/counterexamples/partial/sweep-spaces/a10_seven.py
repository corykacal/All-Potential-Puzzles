import itertools,numpy as np
from scipy.optimize import linprog
T="016 052 156 125 073 042 047 143 174 013 237 243 127 128 018 035 268 062 365 386 064 085 348 465 458".split()
K={frozenset(c) for f in T for k in range(4) for c in itertools.combinations(map(int,f),k)}
R=['530264001','312005694','426501103','041305256','034051312','110320320'];C=[11,12,11,11,9,6]
L={frozenset(s) for k in range(10) for s in itertools.combinations(range(9),k) if all(sum(int(r[i]) for i in s)<=c for r,c in zip(R,C))}
print('six rows exact',L==K,[sum(len(s)==k for s in K) for k in(1,2,3)])
D=['012','245','346','056','138','048'];Fa=[set(map(int,t)) for t in T]
def share(a,b):
    M=[[-(i in N)+(i in F) for i in range(9)] for N in (a,b) for F in Fa]
    return linprog(np.zeros(9),A_ub=M,b_ub=-np.ones(len(M)),bounds=[(0,None)]*9,method='highs').status==0
print('pairs that could share',[(a,b) for a,b in itertools.combinations(D,2) if share(set(map(int,a)),set(map(int,b)))])
