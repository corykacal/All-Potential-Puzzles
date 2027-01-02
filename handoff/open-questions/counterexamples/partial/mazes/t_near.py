# Start at tori that attain the bounds and change random cells. The claim on groups must hold at each step.
import random,sys,time,itertools
from core import *
R=random.Random(int(sys.argv[1]));T=time.time();lim=float(sys.argv[2])
ringxy={(0,0),(0,1),(0,2),(1,0),(1,2)};ringxz={(0,0),(0,2),(1,0),(1,1),(1,2)}
def post(o): return [3,3],{(o,o+1):{(a,b) for a in range(3) for b in range(3)}-{(1,1)}}
def ring(o): return [2,3,3],{(o,o+1):set(ringxy),(o,o+2):set(ringxz)}
def build(kinds):
    s=[];f={}
    for k in kinds:
        a,b=(post if k=='p' else ring)(len(s));s+=a;f.update(b)
    return s,f
for k in(1,2,3):
    for kd in itertools.combinations_with_replacement('pr',k):
        s,f=build(kd);P=legal(s,f)
        if len(P)>800:continue
        b=betti(P);print(kd,len(s),'bars',len(P),'positions',b)
        from math import comb
        assert b==[comb(k,i) for i in range(k+1)]
def maxgroups(N,holey):
    best=0
    def go(i,free,t):
        nonlocal best
        best=max(best,t+len(free)//3)
        for j in range(i,len(holey)):
            a,b=holey[j]
            if a in free and b in free: go(j+1,free-{a,b},t+1)
    go(0,frozenset(range(N)),0);return best
cnt={}
while time.time()-T<lim:
    kd=R.choice([('p','p'),('p','r'),('r','r'),('p','p','p')]);s,f=build(kd);N=len(s)
    for _ in range(12):
        i,j=sorted(R.sample(range(N),2));F=f.setdefault((i,j),{(a,b) for a in range(s[i]) for b in range(s[j])})
        c=(R.randrange(s[i]),R.randrange(s[j]));F^={c}
        P=legal(s,f);b=betti(P);k=len(b)-1
        hol=[e for e,F in f.items() if loose(F,s[e[0]],s[e[1]],True)]
        m=maxgroups(N,hol);assert k<=m,(s,f,b)
        cnt[N,k,m]=cnt.get((N,k,m),0)+1
        if k<2:break
print('(bars, highest hole, groups allowed): machines',sorted(cnt.items()))
