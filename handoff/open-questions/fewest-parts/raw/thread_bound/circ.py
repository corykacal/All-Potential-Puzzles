import itertools, numpy as np, sys, math
from collections import defaultdict
# polynomials: tuple of ints, index = power of v
def padd(a,b):
    n=max(len(a),len(b)); return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n))
def pmul(a,b):
    if not a or not b: return ()
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return tuple(r)
def pneg(a): return tuple(-x for x in a)
def trim(a):
    a=list(a)
    while a and a[-1]==0: a.pop()
    i=0
    while i<len(a) and a[i]==0: i+=1
    return tuple(a[i:])
def mahler(p):
    p=trim(p)
    if not p: return 0.0
    if len(p)==1: return abs(p[0])
    rts=np.roots(p[::-1])
    return abs(p[-1])*np.prod([max(1,abs(z)) for z in rts])
def l1(p): return sum(abs(x) for x in p)
def vecs(r,D,maxn):
    # vectors of r polys of degree<=D with total L1 in [1,maxn]
    n=r*(D+1); out=[]
    def rec(i,rem,cur):
        if i==n:
            if rem<maxn: out.append(tuple(cur))
            return
        for c in range(-rem,rem+1):
            cur.append(c); rec(i+1,rem-abs(c),cur); cur.pop()
    rec(0,maxn,[])
    res=[]
    for t in out:
        res.append(tuple(tuple(t[k*(D+1):(k+1)*(D+1)]) for k in range(r)))
    return res

def content2(p):
    from math import gcd
    g=0
    for x in p: g=gcd(g,x)
    v=0
    while g and g%2==0: g//=2; v+=1
    return v
def oddrate_num(p):
    p=trim(p)
    if not p: return 0.0
    return math.log2(mahler(p))-content2(p)
