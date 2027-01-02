# Three small checks for the audit report loops.md (finite searches, not proofs)
from itertools import product, combinations
def components(S):
    S=set(S); out=[]
    while S:
        q=[S.pop()]; c=set(q)
        while q:
            x=q.pop()
            for i in range(len(x)):
                y=x[:i]+(1-x[i],)+x[i+1:]
                if y in S: S.discard(y); c.add(y); q.append(y)
        out.append(c)
    return out
# 1. Without "joined pictures" no_hidden_piece fails. Even parity on six visible pieces, rules on three.
n=6; R={x for x in product((0,1),repeat=n) if sum(x)%2==0}
assert all(len(c)==1 for c in components(R))            # no visible move inside R at all
# every rule on at most three visible pieces that R meets is empty of content
useful=0
for k in range(1,4):
    for I in combinations(range(n),k):
        for b in product((0,1),repeat=k):
            if all(any(x[i]==v for i,v in zip(I,b)) for x in R): useful+=1
assert useful==0                                        # so no such rules describe R
# a machine with hidden running parities a2,a3 and rules on three pieces (each parity test has 4 clauses,
# a test on three pieces) shows exactly R: split x1+x2=a, a+x3=b, b+x4=c, c+x5=x6
shown={x for x in product((0,1),repeat=n) for a in (0,1) for b in (0,1) for c in (0,1)
       if (x[0]^x[1])==a and (a^x[2])==b and (b^x[3])==c and (c^x[4])==x[5]}
assert shown==R
print("1. parity: hidden pieces never have to move, and cannot be removed: ok")
# 2. A connected place with a hexagon: projecting to one point loses a loop.
H=[x for x in product((0,1),repeat=3) if 0<sum(x)<3]
assert len(components(H))==1
E=[(x,y) for x,y in combinations(H,2) if sum(a!=b for a,b in zip(x,y))==1]
sq=[q for q in combinations(H,4) if sum(1 for p in combinations(q,2) if p in E or p[::-1] in E)==4]
assert len(H)-len(E)==0 and not sq
print("2. one connected place, six poses, six steps, no square: a loop that the graph does not have: ok")
# 3. The two forms of Deform (NoIdleLoops, LoopsKept) have the same squares.
bad=0
for n in (2,3):
    X=list(product((0,1),repeat=n)); nb=lambda x:[x[:i]+(1-x[i],)+x[i+1:] for i in range(n)]
    for s in X:
        for a in nb(s):
            for t in nb(a):
                for b in nb(s):
                    if t in nb(b):
                        i=[k for k in range(n) if s[k]!=a[k]][0]; j=[k for k in range(n) if a[k]!=t[k]][0]
                        u=[k for k in range(n) if s[k]!=b[k]][0]; v=[k for k in range(n) if b[k]!=t[k]][0]
                        proper = i!=j and u==j and v==i     # a LoopsKept square
                        trivial = a==b                       # nothing changes
                        there_back = s==t                    # both sides cancel
                        if not(proper or trivial or there_back): bad+=1
assert bad==0
print("3. every NoIdleLoops square is a LoopsKept square, trivial, or two cancelling pairs: ok")
