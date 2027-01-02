import sys,time,random
from sig import *
def okS(n,P,perm,key):
    M=minima(n,P); below=[[m for m in M if m==y or P[m][y]] for y in range(n)]
    p=[min(key[m] for m in below[y]) for y in range(n)]
    Q=[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)]
    for x in range(n):
        for y in range(n):
            if Q[x][y] and not P[x][y] and p[x]>=p[y]:
                for z in range(n):
                    if Q[x][z] and Q[z][y] and p[x]>=p[z]>=p[y]:
                        for m in below[y]:
                            if p[z]<key[m]<=p[x] and m!=z and not Q[m][z]: return False
    return True
def cands(n,perm):
    a=list(range(n)); b=list(perm)
    return {'a':a,'-a':[-v for v in a],'b':b,'-b':[-v for v in b],'a+b':[i+j for i,j in zip(a,b)],'-(a+b)':[-i-j for i,j in zip(a,b)]}
if __name__=='__main__':
    from collections import Counter
    st=Counter(); tot=Counter()
    if sys.argv[1]=='rand':
        rng=random.Random(1)
        def gen():
            for _ in range(int(sys.argv[2])):
                n=rng.randint(12,22); p=rng.choice([.02,.05,.1,.2,.4]); perm,P=randP(n,p,rng); yield n,perm,P
        src=gen()
    else: src=load(sys.argv[1])
    for n,perm,P in src:
        r={k:okS(n,P,perm,v) for k,v in cands(n,perm).items()}
        for k in r: tot[k]+=r[k]
        st[(r['a'],r['b'],r['-a'],r['-b'])]+=1
        if not any(r.values()): tot['none']+=1
        if not any(r.values()) and not sigma(n,P,perm): print('NO SIGMA',n,perm,[(i,j) for i in range(n) for j in range(n) if P[i][j]],flush=True)
    print(tot,st)
