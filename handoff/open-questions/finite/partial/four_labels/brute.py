# independent brute force of the group lemma: E = F/F_3 (mod 2 lower central series), rank 3, order 512
import itertools
P=[(i,j) for i in range(3) for j in range(i,3)]
def mul(x,y):
    v=x[0]^y[0]; w=x[1]^y[1]
    for k,(i,j) in enumerate(P):
        if x[0]>>i&1 and y[0]>>j&1: w^=1<<k
    return (v,w)
els=[(v,w) for v in range(8) for w in range(64)]
import random
for _ in range(20000):
    a,b,c=random.choice(els),random.choice(els),random.choice(els)
    assert mul(mul(a,b),c)==mul(a,mul(b,c))
def gen(x,y):
    S={(0,0)};st=[(0,0)]
    while st:
        a=st.pop()
        for g in (x,y):
            b=mul(a,g)
            if b not in S: S.add(b);st.append(b)
    return S
e=[(1,0),(2,0),(4,0)]
print("generated",len({1}) , [len(gen(e[i],e[j])) for i,j in((0,1),(0,2),(1,2))])
ok=0;tab={}
for w in range(64):
    t4=(7,w)
    r=[]
    for (i,j,k) in ((0,1,2),(0,2,1),(1,2,0)):
        A=gen(e[i],e[j]);B=gen(e[k],t4);v=e[i][0]^e[j][0]
        r.append(any(z in B for z in A if z[0]==v))
    tab[tuple(r)]=tab.get(tuple(r),0)+1
print(tab)
