from lr import *
import sys
def sub(n,P,perm,keep):
    ks=sorted(keep); r=sorted(perm[i] for i in ks)
    return len(ks),[[P[i][j] for j in ks] for i in ks],[r.index(perm[i]) for i in ks]
def shrink(n,P,perm,bad):
    i=0
    while i<n:
        q=sub(n,P,perm,[j for j in range(n) if j!=i])
        if bad(*q): n,P,perm=q; i=0
        else: i+=1
    return n,P,perm
bad=lambda n,P,perm: not acyclic(n,edges(n,P,perm,0))
if __name__!="__main__": sys.argv=["",0,1]
seen=set()
for n,perm,P in gen(int(sys.argv[1]),int(sys.argv[2]),8,16):
    if bad(n,P,perm):
        m,P2,pm=shrink(n,P,perm,bad); k=(m,tuple(pm),tuple((i,j) for i in range(m) for j in range(m) if P2[i][j]))
        if k not in seen: seen.add(k); print(k,sorted(edges(m,P2,pm,0)-set(k[2])))
