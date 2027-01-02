# exhaustive splitting: every literal list of length 4 (and 5) over n<=3 variables, in order; for every fixed partial reading compare with target.
from comp import *
import collections
def good(C,N,F):  # face legal
    for c in C:
        t=False
        for l in c:
            f=F[abs(l)-1]
            if f==2: t|=(-l in c)
            else: t|=(f==(l>0))
        if not t: return False
    return True
def cells(C,N,fix):
    return {F for F in it.product(*[(0,1,2) if v not in fix else (fix[v],) for v in range(N)]) if good(C,N,F)}
def collapse(S):
    S=set(S); ch=True
    def up(F): return [F[:i]+(2,)+F[i+1:] for i in range(len(F)) if F[i]<2 and F[:i]+(2,)+F[i+1:] in S]
    while ch:
        ch=False
        for F in sorted(S,key=lambda F:-F.count(2)):
            if F in S:
                u=up(F)
                if len(u)==1: S-={F,u[0]}; ch=True
    return S
def sig(S):
    S=collapse(S); return tuple(sum(F.count(2)==d for F in S) for d in range(5))
st=collections.Counter(); ex={}
for n,k in ((1,4),(1,5),(2,4),(2,5),(3,4)):
    for lits in it.product([s*(v+1) for v in range(n) for s in(1,-1)],repeat=k):
        C,N=split([list(lits)],n)
        opp=any(-l in lits for l in lits)
        bad=None
        for fx in it.product((0,1,2),repeat=n):  # closed face of the original cube
            if not good([list(lits)],n,fx): continue
            # preimage of closed face must be contractible
            s=sig(cells(C,N,{v:f for v,f in enumerate(fx) if f<2}))
            if s[0]!=1 or any(s[1:]): bad=(fx,s);break
        st[n,k,opp,bad is not None]+=1
        if bad and not opp: print('UNEXPECTED',lits,bad)
        if bad and (n,k) not in ex: ex[n,k]=(lits,C,bad)
for a in sorted(st): print('n,k,has opposite pair,breaks:',a,st[a])
for a in ex: print(a,ex[a])
