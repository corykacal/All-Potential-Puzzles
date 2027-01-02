# y=b tight configurations: (L,M) lifts. moves: T chains, round f, optional E/F. find closed stuck classes.
import sys
from itertools import combinations
from tok import nbrs
def rnd(L,M,u,v,c,d):
    cl=sorted(((-l)%v if l>=1 else 1-l) for l in L)
    assert len(set(cl))==len(cl)
    nL=frozenset((-(q-d))%v for q in cl)
    assert 0 not in nL,(L,M)
    N2=v+d
    t=sum(1 for q in cl for x in range(q,N2+1,v) if x>=1)
    P=sorted({0}|{((-m)%u if m>=1 else 1-m) for m in M}); r=len(P)
    base=P[t%r]
    nM=frozenset((-(p-base))%u for p in P if p!=base)
    return nL,nM
def cls(u,v,c,d,cs,EF=False):
    res=[];seenall={}
    for k in range(1,v):
        km=k-cs
        if km<0 or km>u-1: continue
        for L in combinations(range(1,v),k):
            for M in combinations(range(1,u),km):
                s=(frozenset(L),frozenset(M))
                if s in seenall: continue
                comp={s};st=[s];good=False
                while st:
                    L1,M1=st.pop()
                    if len(L1)+len(M1)<k+km or v-d in L1 or any((t+v-1) in L1 for t in L1) : good=True;break
                    if any((t+u-1) in M1 for t in M1): good=True;break
                    nb=[rnd(L1,M1,u,v,c,d)]
                    for kk,a,b in nbrs(L1,M1,u,v,c,d):
                        if EF or kk in('T','T-'): nb.append((a,b))
                    for x in nb:
                        if x in seenall:
                            if seenall[x]: good=True
                        if x not in comp: comp.add(x);st.append(x)
                    if good:break
                for x in comp: seenall[x]=good
                if not good: res.append((k,km,sorted([(tuple(sorted(a)),tuple(sorted(b))) for a,b in comp if all(t>0 for t in a) and all(t>0 for t in b)])))
    return res
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2]);EF=int(sys.argv[3])
    for N1 in range(lo,hi+1):
      for N2 in range(lo,hi+1):
        if abs(N1-N2)>1: continue
        for c in range(2,(N1+1)//2):
          for d in range(2,(N2+1)//2):
            for cs in (0,1):
              u,v=N1-c,N2-d
              R=cls(u,v,c,d,cs,EF)
              for r in R: print('c',c,'u',u,'| d',d,'v',v,'case',cs,'k',r[0],r[1],'n',len(r[2]),r[2][:5])
