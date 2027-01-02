# Cayley-Dickson: (a,b)(c,d) = (ac - d* b, da + b c*)
def conj(x):
    n=len(x)
    if n==1: return x[:]
    h=n//2
    return conj(x[:h])+[-t for t in x[h:]]
def mul(x,y):
    n=len(x)
    if n==1: return [x[0]*y[0]]
    h=n//2; a,b,c,d=x[:h],x[h:],y[:h],y[h:]
    p=[u-v for u,v in zip(mul(a,c),mul(conj(d),b))]
    q=[u+v for u,v in zip(mul(d,a),mul(b,conj(c)))]
    return p+q
e=lambda i:[int(k==i) for k in range(8)]
T=[]
for i in range(8):
    row=[]
    for j in range(8):
        z=mul(e(i),e(j)); assert abs(z[i^j])==1 and sum(map(abs,z))==1
        row.append(int(z[i^j]<0))
    T.append(row)
for r in T: print(r)
