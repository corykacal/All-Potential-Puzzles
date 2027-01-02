# translations of the periodic flat must commute in every group in which X^t Y^t Z^t = 1 for t = 0,1,3,8
from itertools import permutations
import sys
def partitions(n,k=1):
    if not n: yield ()
    for i in range(k,n+1):
        for r in partitions(n-i,i): yield (i,)+r
def cycles(parts):
    p=[]
    for k in parts:
        i=len(p); p.extend(range(i+1,i+k)); p.append(i)
    return bytes(p)
pad={n:bytes(256-n) for n in range(2,12)}
def mul(x,y): return y.translate(x+pad[len(x)])          # y first
def inv(x):
    r=bytearray(len(x))
    for i,v in enumerate(x): r[v]=i
    return bytes(r)
def pw(p,n):
    if n<0: p=inv(p); n=-n
    out=bytes(range(len(p)))
    while n:
        if n&1: out=mul(out,p)
        p=mul(p,p); n>>=1
    return out
words=[[(a[0],int(a[2:])) for a in l.split('*')] for l in open('flat_words.txt').read().split('\n')]
found=[]
for n in (7,8):
    for parts in partitions(n):
        x=cycles(parts); x3=pw(x,3); x8=pw(x,8)
        for perm in permutations(range(n)):
            y=bytes(perm); z=mul(x,y); z3=mul(mul(z,z),z)
            if mul(x3,mul(mul(y,y),y))!=z3: continue
            if z==mul(y,x): continue
            if mul(x8,pw(y,8))!=pw(z,8): continue
            found.append((n,x,y))
print(len(found),'noncommuting pairs with hits at 3 and 8')
def order(p):
    q=p; k=1; e=bytes(range(len(p)))
    while q!=e: q=mul(q,p); k+=1
    return k
ok=True; ords=set()
for n,x,y in found:
    val=[]
    for w in words:
        r=bytes(range(n))
        for a,e in w: r=mul(r,pw(x if a=='x' else y,e))
        val.append(r)
    c=all(mul(u,v)==mul(v,u) for u in val for v in val); ok&=c; ords.add((tuple(order(v) for v in val)))
print('translations commute in all of them:',ok,'orders',sorted(ords)[:8])
