from lr import *
def greedy(n,P,key):
    left=set(range(n)); o=[]
    while left:
        av=[i for i in left if not any(P[j][i] for j in left)]
        i=max(av,key=lambda v:key[v]); o.append(i); left.remove(i)
    return o
def coh(n,P,perm,L):
    """exact: groups of new arrows of Q∩L have a common start"""
    pos=[0]*n
    for i,v in enumerate(L): pos[v]=i
    M=minima(n,P); below=[frozenset(m for m in M if m==y or P[m][y]) for y in range(n)]
    R=[[i<j and perm[i]<perm[j] and pos[i]<pos[j] for j in range(n)] for i in range(n)]
    par={(x,y):(x,y) for x in range(n) for y in range(n) if R[x][y] and not P[x][y]}
    def f(u):
        while par[u]!=u: par[u]=par[par[u]]; u=par[u]
        return u
    for (x,y) in list(par):
        for z in range(n):
            if R[x][z] and R[z][y]:
                u=(x,z) if P[z][y] else (z,y)
                par[f(u)]=f((x,y))
    g={}
    for u in par: r=f(u); g[r]=g.get(r,below[u[1]])&below[u[1]]
    return all(g.values())
if __name__=='__main__':
    from cx1 import n as n1,P as P1,perm as pm1
    for name,src in [('cx1',[(n1,pm1,P1)])]+[(f,load(f)) for f in sys.argv[2:]]+[('rand',gen(int(sys.argv[1]),6))]:
        st=Counter()
        for n,perm,P in src:
            k=(coh(n,P,perm,greedy(n,P,list(range(n)))),coh(n,P,perm,greedy(n,P,perm))); st[k]+=1
        print(name,st,flush=True)
