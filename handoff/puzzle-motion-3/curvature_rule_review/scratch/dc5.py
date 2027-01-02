# For rules whose loop group is free and whose walls are all flat: decide double crossings completely.
import sys
sys.path.insert(0,'/home/user/swarm/curvature_rule/lab')
sys.dont_write_bytecode=True
import curvature_rule as cr
from itertools import combinations
def root(w):
    w=list(w); pre=[]
    while w[0]==-w[-1]: pre.append(w[0]); w=w[1:-1]
    L=len(w)
    for p in range(1,L+1):
        if L%p==0 and w[:p]*(L//p)==w: break
    return cr.reduce(tuple(pre)+tuple(w[:p])+cr.inverse(tuple(pre))), L//p
def double(n,R):
    R=set(R); W=cr.loop_words(n,R); assert W is not None
    walls=[]
    for i in range(n):
        for w in cr.walls(n,R,i):
            low={v&~(1<<i) for v in w}
            phi={min(low):()}; todo=[min(low)]
            while todo:
                v=todo.pop()
                for u in cr.steps(n,low)(v):
                    g=cr.reduce(phi[v]+W[v,u])
                    if u not in phi: phi[u]=g; todo.append(u)
                    else: assert phi[u]==g
            walls.append((i,low,phi))
    multi=0
    for (i,A,f),(j,B,g) in combinations(walls,2):
        if i==j: continue
        sq={v for v in A&B if not v>>i&1 and not v>>j&1 and {v|1<<i,v|1<<j,v|1<<i|1<<j}<=R}
        # A has bit i zero, B has bit j zero, so A&B are corners with both zero
        cs=cr.pieces(sq,cr.steps(n,sq)) if sq else []
        C={cr.reduce(f[min(c)]+cr.inverse(g[min(c)])) for c in cs}
        multi+=len(C)>1
        for x in C:
            for y in C:
                if x==y: continue
                z,m=root(cr.reduce(y+cr.inverse(x)))
                if m>1:
                    u=x
                    for s in range(1,m):
                        u=cr.reduce(z+u)
                        if u not in C: return ('FOUND',i,j,sorted(A),sorted(B),m),multi
    return None,multi
if __name__=='__main__':
    codes=[int(x) for x in open('mixed5.txt')]
    tot=0; mm=0
    for c in codes:
        R=[v for v in range(32) if c>>v&1]
        d,m=double(5,R); mm+=m>0
        if d: print(R,d)
        tot+=1
    print('checked',tot,'with two walls crossing in several lifts',mm)
    sys.path.insert(0,'.')
    print('seven:',double(7,cr.seven()))
