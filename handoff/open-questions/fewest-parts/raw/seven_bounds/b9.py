from patch import patches
from sat import odd_torsion
from itertools import permutations
from collections import Counter
# colours: first disk P+R, second P-2Q, third P+Q-2R
H={}
for (a,b),r in {(1,2):(1,1,1),(3,4):(0,-2,1),(5,6):(1,0,-2)}.items():
    H[0,a]=r;H[a,b]=r;H[0,b]=tuple(-x for x in r)
for v in (8,9):
    ms=[]; I=[]
    for j in range(3): ms.append(next((F for F in range(1,16) if patches(H,7,v,j,F)),None))
    print(v,ms)
    if None in ms or sum(ms)>25: continue
    L=[patches(H,7,v,j,25-sum(ms)+ms[j]) for j in range(3)]
    print([Counter(len(t) for t,_ in l) for l in L])
    im=[]
    for l in L:
        o=set()
        for t,u in l:
            for q in permutations(range(7,v)):
                m=list(range(7))+list(q); o.add((len(t),frozenset((min(m[a],m[b]),max(m[a],m[b])) for a,b in u),tuple((m[a],m[b],m[c]) for a,b,c in t)))
        im.append(o)
    n=0;s=set()
    for f0,u0,t0 in im[0]:
        for f1,u1,t1 in im[1]:
            if u0&u1: continue
            for f2,u2,t2 in im[2]:
                if f0+f1+f2==25 and not u2&(u0|u1): n+=1; s.add(tuple(odd_torsion(t0+t1+t2)[:2])); s.add(tuple(odd_torsion(t0+t1+t2)[2])) ; S=frozenset(frozenset(t) for t in t0+t1+t2); ALL.add(S) if 'ALL' in globals() else globals().__setitem__('ALL',{S})
    print(n,s)
import sys; sys.path.insert(0,'lab')
import order_seven as o
ex=frozenset(frozenset(t) for p in o.triangles() for t in p); print('repo example found',ex in ALL,len(ALL))
