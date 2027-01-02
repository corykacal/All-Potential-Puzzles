from lr import *
def edges2(n,P,perm,two=True):
    a=list(range(n)); b=perm
    Q=[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)]
    M=minima(n,P); below=[[m for m in M if m==y or P[m][y]] for y in range(n)]
    lam=[min(below[y]) for y in range(n)]
    E=set()
    for x in range(n):
        for y in range(n):
            if P[x][y]: E.add((x,y))
            if Q[x][y] and not P[x][y] and lam[y]>x and any(P[y][t] and lam[t]<lam[y] for t in range(n)): E.add((y,x))
    for y in range(n):
        for m in below[y]:
            for z in range(n):
                if Q[z][y] and a[z]>a[m] and b[z]<b[m]:
                    if any(Q[w][m] for w in below[z]): E.add((y,z))
                    elif two:
                        for x in range(n):
                            if Q[x][m] and Q[x][z]: E.add((z,x))
    return E
def coherent(n,P,perm,L):
    """direct check of Q∩L with constants last start left of x, else first start"""
    pos=[0]*n
    for i,v in enumerate(L): pos[v]=i
    M=minima(n,P); below=[[m for m in M if m==y or P[m][y]] for y in range(n)]
    R=[[i<j and perm[i]<perm[j] and pos[i]<pos[j] for j in range(n)] for i in range(n)]
    def c(x,y):
        l=[m for m in below[y] if m<x]
        return max(l) if l else min(below[y])
    for x in range(n):
        for y in range(n):
            if P[x][y]: assert R[x][y]
            if R[x][y] and not P[x][y]:
                for z in range(n):
                    if R[x][z] and R[z][y]:
                        if P[z][y]:
                            if c(x,z)!=c(x,y): return False
                        elif c(z,y)!=c(x,y): return False
    return True
if __name__=='__main__':
    for name,src in [(f,load(f)) for f in sys.argv[2:]]+[('rand',gen(int(sys.argv[1]),6))]:
        st=Counter(); 
        for n,perm,P in src:
            o=acyclic(n,edges2(n,P,perm)); k=(bool(o), coherent(n,P,perm,o) if o else None); st[k]+=1
            if k!=(True,True): print(n,perm,[(i,j) for i in range(n) for j in range(n) if P[i][j]])
        print(name,st)
