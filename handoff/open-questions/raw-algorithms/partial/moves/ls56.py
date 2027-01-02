import random,sys
P,C=int(sys.argv[1]),int(sys.argv[2]);M=1<<C
def bad(c):
    return sum(P-len({c[v]}|{c[v^(1<<i)] for i in range(C)}) for v in range(M))
best=99
for seed in range(400):
    R=random.Random(seed);c=[R.randrange(P) for _ in range(M)];b=bad(c);T=1.0
    for it in range(20000):
        v=R.randrange(M);o=c[v];c[v]=R.randrange(P)
        def loc():pass
        n=bad(c)
        if n<=b or R.random()<2.718**((b-n)/max(T,.05)):b=n
        else:c[v]=o
        T*=.9995
        if b==0:break
    best=min(best,b)
    if b==0:print("FOUND",seed,c);break
print(best)
