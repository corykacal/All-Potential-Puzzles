# all triples of faces in 2x3x3; one vertex box 5x3x2
import itertools,sys
sys.path.insert(0,'.')
from core import *
def faces(h,w,corner=True):
    C=list(itertools.product(range(h),range(w)))
    for m in range(1<<(h*w)):
        F={c for k,c in enumerate(C) if m>>k&1}
        if not loose(F,h,w,corner):yield F
A=list(faces(2,3));B=list(faces(3,3));print(len(A),len(B))
found=[]
import collections
memo={}
for a in A:
    for b in A:
        M=[{(y,z) for y in range(3) if (x,y) in a for z in range(3) if (x,z) in b} for x in(0,1)]
        if len(M[0]|M[1])<8:continue
        for c in B:
            P={(x,)+t for x in(0,1) for t in M[x]&c}
            k=frozenset(P)
            if k not in memo:memo[k]=(betti(P)+[0])[1]
            if memo[k]:found.append((a,b,c,memo[k],len(P)))
print('2x3x3 triples with a loop:',len(found));[print(x) for x in found]
