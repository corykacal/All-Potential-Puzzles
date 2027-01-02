"""The rung checker must reject broken designs."""
import B3_check_rung as c
from fractions import Fraction as F
ok=dict(n=2,f={0:1},r=[0,1],tm={1:1},tp={0:1},w=2); c.Rung(**ok).check()
def mut(name,patch):
    R=c.Rung(**ok); o=R.cons
    R.cons=lambda mid,s:patch(R,mid,*o(mid,s))
    try: R.check(); print(name,'NOT DETECTED')
    except AssertionError as e: print(name,'rejected',str(e)[:60])
mut('no X-Y tie',lambda R,m,B,C:(B,[k for k in C if k[0][0]=='d' or k[1][0]=='d']))
mut('no display tie',lambda R,m,B,C:(B,[k for k in C if not(k[0][0]=='d' or k[1][0]=='d')]))
mut('no stop walls',lambda R,m,B,C:({v:((-b[1],b[1]) if v[0]=='y' and b[1]<0 and 12<m<R.T-12 else b) for v,b in B.items()},C))
# lane_plate leak: first ramp p=i(x-2)/n + u must stay <= 4n+1
for n in range(2,7):
    for m in range(1,n):
        u=4*(n-m)-1
        assert [i for i in range(1,n+1) if 4*i+u<=4*n+1-F(1,4)]==list(range(1,m+1))
        assert [i for i in range(1,n+1) if 4*i+u<=4*n+1+F(1,4)]==list(range(1,m+1))
print('lane offset thresholds checked n<=6')
