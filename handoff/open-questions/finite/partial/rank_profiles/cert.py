"""integer score certificates that the relaxed region stops at the stated pairs"""
import sys
from math import comb
import numpy as np
from scipy.optimize import linprog
from front import profs
def cert(n,tmax,Q):  # no cover with products <= Q (span Q-1) and length<=tmax
    ps=profs(n,tmax,Q); W=comb(n,n//2); a=[comb(n,r) for r in range(1,n+1)]
    A=np.zeros((len(ps),n+1))
    for i,p in enumerate(ps):
        for r in p: A[i,r-1]=1
        A[i,n]=-1
    c=np.r_[-np.array(a,float),W]/W
    R=linprog(c,A_ub=A,b_ub=np.zeros(len(ps)),bounds=[(0,1)]*n+[(0,None)],method='highs')
    if R.fun>-1e-12: return None
    y=R.x
    for D in range(1,400):
        for sc in ([y[n]] if y[n]>1e-9 else [1]):
            s=[int(np.floor(v*D/sc+1e-7)) for v in y[:n]] if y[n]>1e-9 else [int(round(v)) for v in y[:n]]
            d=max(sum(s[r-1] for r in p) for p in ps); ex=sum(x*z for x,z in zip(a,s))-d*W
            if ex>0: return s,d,ex,len(ps)
    return 'fail',y
if __name__=='__main__':
    for n in range(6,23):
        from front import lp
        rows={6:[(5,17)],7:[(5,31)],8:[(5,31)],9:[(6,49)],10:[(6,47)],11:[(6,71)],12:[(6,79)],13:[(6,111),(7,97)],14:[(6,111)],15:[(7,159)],16:[(7,167)],17:[(7,223)],18:[(7,239)],19:[(7,287)],20:[(7,287)],21:[(7,527),(8,383)],22:[(7,439),(8,383)]}[n]
        for i,(k,Q) in enumerate(rows):
            t=n if i==len(rows)-1 else k-1
            print(n,k,Q,'lengths',t,cert(n,t,Q),flush=True)
