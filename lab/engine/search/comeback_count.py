# Comeback. Counts weight sets that balance in one way. Run: python comeback_count.py
from comeback import *
C,P,res=scan((0,),6,12,99); u=[x for x in res if x[0]==2]; q=np.array([c[0] for c in C]); r=np.array([c[1] for c in C]); ok=0
for k,m,c,s,W in u:
    w=np.array((0,)+W)[P]; b=((w@q)==0)&((w@r)==0); ok+=int((P[b][:,6]!=0).all())
print('all 924 sets of six from 1..12: some balance',len(res),'single mirror pair',len(u),'of which the lay-by is used in the answer',ok)
# can a full ring ever be a single answer? count ring-full answers by set
n=[int((((np.array((0,)+x[4])[P]@q)==0)&((np.array((0,)+x[4])[P]@r)==0)&(P[:,6]==0)).sum()) for x in res]; print('ring-full balanced positions per set take the values',sorted(set(n)))
W=(3,7,9,10,11,12); w=np.array((0,)+W)[P]; b=((w@q)==0)&((w@r)==0); print('answers for',W,[[((0,)+W)[t] for t in p] for p in P[b]])
n8=8
