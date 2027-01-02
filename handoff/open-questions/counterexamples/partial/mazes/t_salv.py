import itertools
from core import *
xy={(0,0),(0,1),(0,2),(1,0),(1,2)};xz={(0,0),(0,2),(1,0),(1,1),(1,2)}
for d in(1,2,3):
    E=list(itertools.combinations(range(d),2))
    for m in range(1<<len(E)):
        L={e for t,e in enumerate(E) if m>>t&1}
        s=[2,3,3]*d;f={}
        for i in range(d):f[3*i,3*i+1]=xy;f[3*i,3*i+2]=xz
        for i,j in E:
            if (i,j) not in L:f[3*i+1,3*j+1]={(a,b) for a in range(3) for b in range(3) if a==0 or b==0}
        assert not any(loose(F,s[a],s[b]) for (a,b),F in f.items())
        P=legal(s,f);cl=[sum(all(e in L for e in itertools.combinations(c,2)) for c in itertools.combinations(range(d),k)) for k in range(d+1)]
        while cl[-1]==0:cl.pop()
        assert len(P)==sum(7**k*5**(d-k)*n for k,n in enumerate(cl));b=betti(P);assert b==cl,(b,cl)
print('commutation graphs on up to 3 vertices: cliques = Betti numbers')
