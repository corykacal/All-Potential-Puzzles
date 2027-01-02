# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# Least number of readings for a filled polygon with m corners, three ways to add.
# A tree (four-point) pseudometric on the corners is a sum of weighted compatible splits.
# S: c*d = sum of k tree pseudometrics.   F: c*d = sum of k |f x - f y|.
import itertools, sys
from fractions import Fraction as Q
def d(m,i,j): a=abs(i-j); return min(a,m-a)
def rank(rows):
    rows=[r[:] for r in rows]; r=0; n=len(rows[0])
    for c in range(n):
        p=next((i for i in range(r,len(rows)) if rows[i][c]),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]; q=rows[r][c]; rows[r]=[x/q for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]: f=rows[i][c]; rows[i]=[x-f*y for x,y in zip(rows[i],rows[r])]
        r+=1
    return r
def splits_ok(m):
    """Splits that can occur with positive weight: those that are additive on every shortest path."""
    good=[]
    for mask in range(1,1<<(m-1)):
        s=lambda i:(mask>>i)&1
        cut=lambda i,j:int(s(i)!=s(j))
        if all(cut(a,b)+cut(b,c)==cut(a,c) for a in range(m) for b in range(m) for c in range(m) if d(m,a,b)+d(m,b,c)==d(m,a,c)):
            good.append(tuple(s(i) for i in range(m)))
    return good
def compatible(a,b):
    return len({(x,y) for x,y in zip(a,b)})<4
def least_cover(n,ok):
    """Least number of classes with every class pairwise ok (graph colouring of the complement)."""
    for k in range(1,n+1):
        col=[0]*n
        def go(i,used):
            if i==n: return True
            for c in range(min(used+1,k)):
                if all(col[j]!=c or ok(i,j) for j in range(i)):
                    col[i]=c
                    if go(i+1,max(used,c+1)): return True
            return False
        if go(0,0): return k
def chain(a,b):
    """Both splits come from one real reading: after choosing sides one is inside the other (threshold cuts)."""
    return compatible(a,b)
def chains_ok(S):
    """A set of splits is the set of threshold cuts of one reading iff sides can be chosen nested."""
    n=len(S)
    for signs in itertools.product((0,1),repeat=n):
        T=[frozenset(i for i,x in enumerate(s) if x==g) for s,g in zip(S,signs)]
        if all(x<=y or y<=x for x in T for y in T): return True
    return False
def least_chains(S):
    n=len(S)
    for k in range(1,n+1):
        cl=[[] for _ in range(k)]
        def go(i,used):
            if i==n: return True
            for c in range(min(used+1,k)):
                cl[c].append(S[i])
                if chains_ok(cl[c]) and go(i+1,max(used,c+1)): return True
                cl[c].pop()
            return False
        if go(0,0): return k
for m in range(3,11):
    S=splits_ok(m)
    pairs=list(itertools.combinations(range(m),2))
    rows=[[Q(int(s[i]!=s[j])) for s in S] for i,j in pairs]
    ind=rank(rows)==len(S)
    w=[sum(1 for s in S if s[i]!=s[j]) for i,j in pairs]
    ratio={Q(x,d(m,i,j)) for x,(i,j) in zip(w,pairs)}
    print(m,'splits',len(S),'independent',ind,'all weights one gives factor',ratio,
          'S',least_cover(len(S),lambda i,j:compatible(S[i],S[j])),'F',least_chains(S),'ceil',(m+1)//2)
