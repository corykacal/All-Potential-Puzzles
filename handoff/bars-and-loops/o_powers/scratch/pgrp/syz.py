import itertools, sys
from ncgb import lam, nf, gb
# p=2: find syzygies: combos of u r_b v (|u|+|v|=a) lying in ideal (r_a)
p=2; a,b=int(sys.argv[1]),int(sys.argv[2])
order=lambda w:w.replace('x','b').replace('y','a')
G=gb([lam(a,p)],p,a+b,order,False)
rb=lam(b,p)
rows=[]
words=[]
for i in range(a+1):
    for t in itertools.product('xy',repeat=a):
        w=''.join(t); words.append((w[:i],w[i:]))
vecs=[]
for (u,v) in words:
    f={u+w+v:c for w,c in rb.items()}
    g=nf(f,G,p,order)
    vecs.append(frozenset(g))
# gaussian elimination over F2 tracking combos
piv={}; null=[]
for k,s in enumerate(vecs):
    s=set(s); c={k}
    while s:
        m=max(s)
        if m in piv:
            s^=piv[m][0]; c^=piv[m][1]
        else:
            piv[m]=(s,c); break
    if not s: null.append(c)
print('nullity',len(null))
# reduce nullspace to RREF for reading
null=[set(c) for c in null]
for i,c in enumerate(null):
    print(len(c),' '.join('%s.%s'%words[k] for k in sorted(c)))
