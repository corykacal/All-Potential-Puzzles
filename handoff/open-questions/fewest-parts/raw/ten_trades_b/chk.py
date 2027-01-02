import sys
sys.path.insert(0,'lab')
from itertools import combinations, product
from collections import Counter
def verify(core,trades,n=12):
    D='0123456789abcdef'
    tr=lambda s:{tuple(sorted(D.index(c) for c in w)) for w in s.split()}
    core=tr(core); trades=[(tr(a),tr(b)) for a,b in trades]
    res={}
    for bits in product((0,1),repeat=len(trades)):
        F=set(core)
        for t,b in zip(trades,bits):
            assert not F & t[b]; F|=t[b]
        pc=Counter(e for f in F for e in combinations(f,2))
        assert pc==Counter({e:2 for e in combinations(range(n),2)}) and len(F)==n*(n-1)//3
        # resolved surface: union-find on corners (face,vertex) glued across edges; components of corners = surface vertices
        par={(f,v):(f,v) for f in F for v in f}
        def find(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        own={}
        for f in F:
            for e in combinations(f,2): own.setdefault(e,[]).append(f)
        for e,(f,g) in own.items():
            for v in e: par[find((f,v))]=find((g,v))
        V=len({find(x) for x in par})
        # orientation double cover: nodes (f,sign); connected iff one comp => connected nonorientable
        p2={(f,s):(f,s) for f in F for s in (1,-1)}
        def fd(x):
            while p2[x]!=x: x=p2[x]
            return x
        def sg(f,e): # sign of edge e (increasing) in boundary of increasing f
            return -1 if (f[0],f[2])==e else 1
        for e,(f,g) in own.items():
            for s in (1,-1): p2[fd((f,s))]=fd((g,-s*sg(f,e)*sg(g,e)))
        comps=len({fd(x) for x in p2})
        chi=V-n*(n-1)//2+len(F)
        res[bits]=(2-chi, comps==1)
    return res
core="01b 037 056 079 0ab 126 129 147 157 15a 168 235 24b 26a 278 29b 34a 35b 369 459 45a 467 48b 56b 589 67b 69a 8ab"
T=[("039 046 368 489","036 049 389 468"),("024 134 018 238","014 234 028 138"),("19a 37a 13b 79b","13a 79a 19b 37b"),("02a 058 257 78a","025 08a 27a 578")]
print(core.count(' ')+1)
