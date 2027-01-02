pad={n:bytes(256-n) for n in range(2,40)}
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
def order(p):
    q=p; k=1; e=bytes(range(len(p)))
    while q!=e: q=mul(q,p); k+=1
    return k
