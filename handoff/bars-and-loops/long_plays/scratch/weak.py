import sys;sys.path.insert(0,'../lab')
from long_plays import *
def weakrings(n):
    def rule(i,a,j,b):
        if a!=1 or j>i: return True
        return b!=0 if j==i-1 else b!=2
    return machine([3]*n,rule)
for n in range(1,7):
    m=weakrings(n);print(n,flood(*m,(0,)*n)[(0,)*(n-1)+(2,)])
