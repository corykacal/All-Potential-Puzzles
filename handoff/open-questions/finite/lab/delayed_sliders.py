import itertools,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from window_parity import price,chains
def build(chs):
    """chs: list of chains, each list of patterns strings label0.. low threshold first. returns boxes[label][slider]"""
    k=len(chs[0][0]);bx=[[] for _ in range(k)]
    for ch in chs:
        for a in range(k):
            s=''.join(p[a] for p in ch)
            h=s.count('H');n=s.count('N');assert s=='H'*h+'N'*n+'L'*(len(s)-h-n),(ch,a)
            bx[a].append((h,h+n+(1 if a==0 else 0)))
    return bx
A=[['HHHHN','HHHHL','HNNNL','HNNLL'],['HHNHH','HHLHH','HNLNN','HNLNL'],['HHHNH','HHHLH','HNNLN','HNLLN'],['HNNNN','HLNNL'],['HNNNN','HLNLN'],['HNNNN','HLLNN','HLLLL']]
B=[['HHHHN','HHHHL','HNNNL','HNNNL','HNLLL'],['HHNHH','HHLHH','HNLNN','HNLNN','HLLNL'],['HHHNH','HHHLH','HNNLN','HNNLN','HLLLN'],['HNNNN','HNNNN','HLNNN','HLNLL']]
a,b=build(A),build(B)
for g in (a,b):
    print(g)
    k=5
    for i in range(k):
        assert any(l>0 for l,h in g[i]); assert all(h>l for l,h in g[i])
        for j in range(i): assert any(x[1]<y[0] or y[1]<x[0] for x,y in zip(g[i],g[j])),(i,j)
def red(k,n):
    def rec(w):
        if len(w)==n: yield tuple(w);return
        for x in range(k):
            if not w or w[-1]!=x: yield from rec(w+[x])
    return rec([])
for n in (1,2,3,4,5,6,7,8):
    d={}
    tot=0
    for w in red(5,n):
        tot+=1
        t=price(w,a)-price(w,b)
        if t: d[w]=t
    print(n,tot,len(d),set(d.values()),next(iter(d.items()),None))
print(price((0,1,2,3,4,1,0),a),price((0,1,2,3,4,1,0),b))
