import sys
from math import comb
from front import lp
from frontlift import trim
n,k,Q=map(int,sys.argv[1:4])
for s in range(int(sys.argv[4])):
    R,ps=lp(n,k-1,Q+1,True,s); c=trim(n,ps,R.x)
    print(R.fun,' '.join(''.join('0123456789abcdefghijklmn'[q] for q in p)+':'+str(v) for p,v in sorted(c.items())))
