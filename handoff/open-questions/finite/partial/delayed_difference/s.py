import sys,itertools,time
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack,identity
from pysat.solvers import Solver
n1,n2=int(sys.argv[1]),int(sys.argv[2])
sep=not(len(sys.argv)>4)
K=5
# pattern tuple: 2 high,1 free,0 low
pats=[p for p in itertools.product((0,1,2),repeat=K) if 2 in p]
idx={p:i for i,p in enumerate(pats)}
N=len(pats)
rows={}
for F in range(32):
    out=[a for a in range(K) if not F>>a&1]
    for i,a in enumerate(out):
        for b in out[i:]:
            rows[F,a,b]=len(rows)
R=len(rows)
A=np.zeros((R,2*N),dtype=int)
for i,p in enumerate(pats):
    F=sum(1<<a for a in range(K) if p[a]==1)
    hi=[a for a in range(K) if p[a]==2]
    for x,a in enumerate(hi):
        for b in hi[x:]:
            A[rows[F,a,b],i]=1; A[rows[F,a,b],i+N]=-1
# sum A lam = delta_a * sgn
D=np.zeros((R,K),dtype=int)
for (F,a,b),r in rows.items():
    if a==b: D[r,a]=(-1)**bin(F).count('1')
b0=D[:,0]; Dr=D[:,1:]
z=lambda g,i:1+g*N+i
nv=2*N
x={}
for g,n in enumerate((n1,n2)):
    for j in range(n):
        for i in range(N):
            nv+=1; x[g,j,i]=nv
S=Solver(name='cadical153')
comp=lambda p,q: all(a<=b for a,b in zip(p,q)) or all(a>=b for a,b in zip(p,q))
inc=[(i,j) for i in range(N) for j in range(i) if not comp(pats[i],pats[j])]
for g,n in enumerate((n1,n2)):
    for i in range(N):
        S.add_clause([-z(g,i)]+[x[g,j,i] for j in range(n)])
    for j in range(n):
        for i in range(N): S.add_clause([-x[g,j,i],z(g,i)])
        for a,b in inc: S.add_clause([-x[g,j,a],-x[g,j,b]])
perms=[(0,)+p for p in itertools.permutations(range(1,K))]
pm=[[idx[tuple(p[s[a]] for a in range(K))] for p in pats] for s in perms]
def addall(pos,neg=()):
    seen=set()
    for m in pm:
        c=tuple(sorted([1+(v//N)*N+m[v%N] for v in pos]+[-(1+(v//N)*N+m[v%N]) for v in neg]))
        if c not in seen: seen.add(c); S.add_clause(list(c))
    return len(seen)
for F in itertools.product((0,1),repeat=K-1):
    g=sum(F)%2
    S.add_clause([z(g,i) for i,p in enumerate(pats) if p[0]==2 and all((p[a]==1)==(F[a-1]==1) for a in range(1,K))])
if sep:
    for g in (0,1):
        for a in range(K):
            S.add_clause([z(g,i) for i,p in enumerate(pats) if p[a]==2])
            for b in range(a):
                S.add_clause([z(g,i) for i,p in enumerate(pats) if {p[a],p[b]}=={0,2}])
# symmetry: full set on slider 0 of game 1
S.add_clause([x[0,0,idx[(2,1,1,1,1)]]])
def cut(sup):
    """min sum over outside max(0,-(yA)) ; s.t. yA>=0 on sup, y.b=-1, y.Dr=0"""
    ins=sorted(sup); outs=[v for v in range(2*N) if v not in sup]
    # vars y(R) free, s(outs)>=0 : yA+s>=0
    AT=csr_matrix(A.T)
    Aub=vstack([hstack([-AT[ins],csr_matrix((len(ins),len(outs)))]),hstack([-AT[outs],-identity(len(outs))])]).tocsr()
    Aeq=hstack([csr_matrix(D.T),csr_matrix((K,len(outs)))]).tocsr()
    c=np.concatenate([np.zeros(R),np.ones(len(outs))+RNG.random(len(outs))*.3])
    r=linprog(c,A_ub=Aub,b_ub=np.zeros(2*N),A_eq=Aeq,b_eq=[-1]+[0]*(K-1),bounds=[(None,None)]*R+[(0,None)]*len(outs),method='highs')
    if r.status==2: return None
    assert r.status==0,r.message
    return r.x[:R]
RNG=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
def exact(y):
    for den in (1,2,3,4,6,12,24,60,120,720,5040):
        w=np.rint(y*den)
        if np.abs(w-y*den).max()<1e-6:
            w=w.astype(int)
            if w@b0==-den and not (w@Dr).any(): return w
    raise Exception('no rational')
def main():
    it=0;t0=time.time();tot=0;certs=[]
    while True:
        if not S.solve():
            print('UNSAT',n1,n2,'cuts',it,'clauses',tot,time.time()-t0)
            np.save(f'certs_{n1}_{n2}.npy',np.array(certs)); return
        m=S.get_model()
        sup={v for v in range(2*N) if m[v]>0}
        y=cut(sup)
        if y is None:
            lam=linprog(np.concatenate([np.ones(2*N),np.zeros(K-1)]),A_eq=np.hstack([A,-Dr]),b_eq=b0,bounds=[(0,None) if v in sup else (0,0) for v in range(2*N)]+[(None,None)]*(K-1),method='highs')
            print('SAT',n1,n2,it,time.time()-t0,'delta',lam.x[2*N:])
            for g,n in enumerate((n1,n2)):
                for j in range(n):
                    ch=[i for i in range(N) if m[x[g,j,i]-1]>0]
                    ch.sort(key=lambda i:-sum(pats[i]))
                    print(g,j,[(''.join('LNH'[c] for c in pats[i]),round(lam.x[g*N+i],4)) for i in ch])
            return
        w=exact(y); ya=w@A
        neg=[v for v in range(2*N) if ya[v]<0]
        assert not any(v in sup for v in neg)
        certs.append(w)
        tot+=addall(neg); it+=1
        if it%50==0: print(it,tot,len(neg),round(time.time()-t0,1),flush=True)
main()
