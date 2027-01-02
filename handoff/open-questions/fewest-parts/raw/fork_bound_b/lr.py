import sys,random
from sig import *
from collections import Counter
def edges(n,P,perm,mode):
    a=list(range(n)); b=perm
    Q=[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)]
    M=minima(n,P); below=[[m for m in M if m==y or P[m][y]] for y in range(n)]
    E=set()
    for x in range(n):
        for y in range(n):
            if P[x][y]: E.add((x,y))
            if Q[x][y] and not P[x][y] and not any(a[m]<a[x] for m in below[y]): E.add((y,x))
    for y in range(n):
        for m in below[y]:
            for z in range(n):
                if Q[z][y] and a[z]>a[m] and b[z]<b[m]:
                    if any(Q[w][m] for w in below[z]): E.add((y,z))
                    elif mode==1:
                        if any(Q[w][m] and Q[w][z] for w in M): E.add((y,z))
                    elif mode==2:
                        for x in range(n):
                            if Q[x][m] and Q[x][z]: E.add((z,x))
    return E
def acyclic(n,E):
    ind=[0]*n; out=[[] for _ in range(n)]
    for x,y in E: ind[y]+=1; out[x].append(y)
    st=[i for i in range(n) if not ind[i]]; o=[]
    while st:
        v=st.pop(); o.append(v)
        for w in out[v]:
            ind[w]-=1
            if not ind[w]: st.append(w)
    return o if len(o)==n else None
def gen(N,seed,lo=8,hi=22):
    rng=random.Random(seed)
    for _ in range(N):
        n=rng.randint(lo,hi); p=rng.choice([.02,.05,.1,.2,.4]); perm,P=randP(n,p,rng); yield n,perm,P
if __name__=='__main__':
    for name,src in [(f,load(f)) for f in sys.argv[1:]]+[('rand',gen(3000,5))]:
        st=Counter(); 
        for n,perm,P in src:
            st[tuple(bool(acyclic(n,edges(n,P,perm,mode))) for mode in (0,1,2))]+=1
        print(name,st)
