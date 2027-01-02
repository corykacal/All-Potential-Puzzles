import sys,time
from pysat.solvers import Cadical153
from itertools import product,combinations
def loose(n,m,P):
    wall=set(product(range(n),range(m)))-P
    st=[c for c in wall if c[0] in(0,n-1) or c[1] in(0,m-1)]; wall-=set(st)
    while st:
        r,c=st.pop()
        for q in((r-1,c),(r+1,c),(r,c-1),(r,c+1)):
            if q in wall: wall.remove(q); st.append(q)
    return wall
class S:
    def __init__(s): s.n=0; s.cl=[]
    def v(s): s.n+=1; return s.n
    def a(s,*c): s.cl.append(list(c))
def face(s,X,a,b,K):
    # X[i,j] true=open; every closed cell reaches rim by closed cells in <=K steps
    prev={}
    for i in range(a):
        for j in range(b):
            if i in(0,a-1) or j in(0,b-1): prev[i,j]=-X[i,j]
            else: prev[i,j]=None
    for k in range(K):
        new={}
        for i in range(a):
            for j in range(b):
                if i in(0,a-1) or j in(0,b-1): new[i,j]=prev[i,j]; continue
                src=[prev[q] for q in((i-1,j),(i+1,j),(i,j-1),(i,j+1),(i,j)) if prev[q] is not None]
                if not src: new[i,j]=None; continue
                r=s.v(); new[i,j]=r
                s.a(-r,-X[i,j]); s.a(-r,*src)
        prev=new
    for c,r in prev.items():
        if c[0] in(0,a-1) or c[1] in(0,b-1): continue
        if r is None: s.a(X[c])
        else: s.a(X[c],r)
def one(n,m,P,T,K=8,att=True):
    P=set(P); L=loose(n,m,P)
    s=S()
    Y={(v,w):s.v() for v in range(n) for w in range(T)}
    Z={(u,w):s.v() for u in range(m) for w in range(T)}
    for (v,u) in L:
        for w in range(T): s.a(-Y[v,w],-Z[u,w])
    A={}
    for (v,u) in P:
        for w in range(T):
            x=A[v,u,w]=s.v(); s.a(-x,Y[v,w]); s.a(-x,Z[u,w]); s.a(x,-Y[v,w],-Z[u,w])
        s.a(*[A[v,u,w] for w in range(T)])
        # contiguity: once ended never again
        e=[s.v() for _ in range(T)]
        for w in range(1,T):
            s.a(-A[v,u,w-1],A[v,u,w],e[w]); s.a(-e[w-1],e[w]); s.a(-e[w],-A[v,u,w])
        s.a(-e[0])
    for (v,u) in P:
        for q in((v+1,u),(v,u+1)):
            if q in P:
                xs=[]
                for w in range(T):
                    x=s.v(); s.a(-x,A[v,u,w]); s.a(-x,A[q[0],q[1],w]); xs.append(x)
                s.a(*xs)
    if att: face(s,Y,n,T,K); face(s,Z,m,T,K)
    with Cadical153(bootstrap_with=s.cl) as sol:
        if not sol.solve(): return None
        M=set(x for x in sol.get_model() if x>0)
    return [[1 if Y[v,w] in M else 0 for w in range(T)] for v in range(n)],[[1 if Z[u,w] in M else 0 for w in range(T)] for u in range(m)]
def grid(n,m,L): return set(product(range(n),range(m)))-set(L)
def show(r):
    if not r: print('none'); return
    for X in r: print('\n'.join(''.join('#.'[c] for c in row) for row in X)); print()
if __name__=='__main__':
    tests={'two far':(5,5,[(1,1),(3,3)]),'two adj':(4,4,[(1,1),(2,2)]),'three diag':(7,7,[(1,1),(3,3),(5,5)]),
     'grid2':(5,5,[(1,1),(1,3),(3,1),(3,3)]),'three perm':(7,7,[(1,3),(3,5),(5,1)]),'corner3':(5,5,[(1,1),(1,3),(3,3)]),'L':(5,5,[(1,1),(2,1),(3,1),(3,2),(3,3)])}
    for name,(n,m,L) in tests.items():
        for T in range(2,9):
            t=time.time(); r=one(n,m,grid(n,m,L),T)
            print(name,T,bool(r),round(time.time()-t,2),flush=True)
            if r: show(r); break
