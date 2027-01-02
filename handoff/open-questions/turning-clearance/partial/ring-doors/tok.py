# token model at X=plain: L (mush in B interior), M (bells in A interior), y. Moves T,E,F with w not rising. Reduction: w drops, or y=b & v-c' in L, or y=m & u-c in M.
import sys
from itertools import combinations
from collections import Counter,deque
def nbrs(L,M,u,v,c,d):  # d = c'
    L=set(L);M=set(M);out=[]
    w=len(L)+len(M)
    if v-1 not in L and 2-c not in M: out.append(('T',frozenset(l+1 for l in L),frozenset(m-1 for m in M)))
    if u-1 not in M and 2-d not in L: out.append(('T-',frozenset(l-1 for l in L),frozenset(m+1 for m in M)))
    def sig(L,M):
        L=set(L);M=set(M)
        for a,b in((u-1,v-1),(0,0)):
            x,y=a in M,b in L
            if x==y:
                if x: M.discard(a);L.discard(b)
                else: M.add(a);L.add(b)
        return L,M
    nB=v-1+d-1;nA=u-1+c-1
    def rB(L,s): return {((l+s-(2-d))%nB)+(2-d) for l in L}
    def rA(M,s): return {((m+s-(2-c))%nA)+(2-c) for m in M}
    def add(k,L2,M2):
        if len(L2)+len(M2)<=w: out.append((k,frozenset(L2),frozenset(M2)))
    if u-1 in M: a,b=sig(L,M);add('E',rB(a,1),b)
    if v-1 in L: a,b=sig(L,M);add('F',a,rA(b,1))
    if 2-d not in L: add('E-',*sig(rB(L,-1),M))
    if 2-c not in M: add('F-',*sig(L,rA(M,-1)))
    return out
def closure(L,M,y,u,v,c,d,stop=True):
    s=(frozenset(L),frozenset(M));seen={s};q=deque([s]);w=len(L)+len(M)
    while q:
        L,M=q.popleft()
        if len(L)+len(M)<w: return True,seen
        if y=='b' and v-d in L: return True,seen
        if y=='m' and u-c in M: return True,seen
        for k,a,b in nbrs(L,M,u,v,c,d):
            if (a,b) not in seen: seen.add((a,b));q.append((a,b))
    return False,seen
if __name__=='__main__':
    tot=Counter();ex={}
    for N1 in range(5,int(sys.argv[1])+1):
      for N2 in range(N1-1,N1+2):
        if N2<5: continue
        for c in range(2,(N1+1)//2):
          for d in range(2,(N2+1)//2):
            u,v=N1-c,N2-d
            for cs in (0,1):   # case I: |L|=|M| for y=b ; case II |L|=|M|+1
              for k in range(1,v):
                km=k-cs
                if km<0 or km>u-1: continue
                f=[]
                for L in combinations(range(1,v),k):
                    for M in combinations(range(1,u),km):
                        ok,seen=closure(L,M,'b',u,v,c,d)
                        if not ok: f.append((L,M))
                if f: print(N1,c,N2,d,'u',u,'v',v,'case',cs,'k',k,len(f),'target',v-d,f[:6])
