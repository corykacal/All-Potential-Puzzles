# verify clause gate x|y|z with hidden s,t in {0,1,2}, and the woven version with lagging copy
from itertools import product
from collections import deque
def comps(S):
    S=set(S);n=0
    while S:
        n+=1;q=[S.pop()]
        while q:
            a=q.pop()
            for i in range(len(a)):
                for d in(-1,1):
                    b=a[:i]+(a[i]+d,)+a[i+1:]
                    if b in S:S.remove(b);q.append(b)
    return n
# x-t: x=0 => t>=1 ; y-s: y=0 => s>=1 ; z-s: z=0 => s<=1 ; zc-t: zc=0 => t<=1 ; zc<=z ; (s,t)!=(1,1)
def ok(x,y,z,c,s,t): return (x or t>=1) and (y or s>=1) and (z or s<=1) and (c or t<=1) and c<=z and (s,t)!=(1,1)
St=[a for a in product((0,1),(0,1),(0,1),(0,1),range(3),range(3)) if ok(*a)]
for v in product((0,1),repeat=3):
    F=[a[3:] for a in St if a[:3]==v]; print(v,len(F),comps(F))
for i in range(3):
    for o in product((0,1),repeat=2):
        v=[*o[:i],0,*o[i:]];w=v[:];w[i]=1
        F=[a[3:] for a in St if a[:3]==tuple(v)];G={a[3:] for a in St if a[:3]==tuple(w)}
        I=[a for a in F if a in G]
        if F: print('edge',v,w,len(I),comps(I))
