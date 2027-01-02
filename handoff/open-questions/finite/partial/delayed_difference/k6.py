import sys,itertools,time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack,identity
from pysat.solvers import Solver
# case: 'II' a!=b ; 'I' a=b size 4; 'III' only size5
n1,n2,case=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
K=6;FULL=63
pats=[p for p in itertools.product((0,1,2),repeat=K) if 2 in p]
idx={p:i for i,p in enumerate(pats)};N=len(pats)
rows={}
for F in range(64):
    out=[a for a in range(K) if not F>>a&1]
    for i,a in enumerate(out):
        for b in out[i:]: rows[F,a,b]=len(rows)
R=len(rows)
A=np.zeros((R,2*N),dtype=int)
for i,p in enumerate(pats):
    F=sum(1<<a for a in range(K) if p[a]==1);hi=[a for a in range(K) if p[a]==2]
    for x,a in enumerate(hi):
        for b in hi[x:]: A[rows[F,a,b],i]=1;A[rows[F,a,b],i+N]=-1
pop=lambda x:bin(x).count('1')
par=[]
for S in range(64):
    if pop(S)>=4:
        out=[a for a in range(K) if not S>>a&1]
        for i,a in enumerate(out):
            for b in out[i:]:
                if case=='II' and a==b and pop(S)==4: continue
                if case=='III' and pop(S)==4: continue
                par.append((S,a,b))
main={'II':(0b111100,0,1),'I':(0b011110,0,0),'III':(0b111110,0,0)}[case]
par.remove(main);par=[main]+par
D=np.zeros((R,len(par)),dtype=int)
for c,(S,a,b) in enumerate(par):
    F=S
    while True:
        D[rows[F,a,b],c]=(-1)**(pop(S)-pop(F))
        if F==0: break
        F=(F-1)&S
b0=D[:,0];Dr=D[:,1:]
nv=2*N;x={}
S_=Solver(name='cadical153')
comp=lambda p,q: all(a<=b for a,b in zip(p,q)) or all(a>=b for a,b in zip(p,q))
P=np.array(pats)
inc=[]
for i in range(N):
    le=(P[:i]<=P[i]).all(1)|(P[:i]>=P[i]).all(1)
    inc+=[(i,int(j)) for j in np.nonzero(~le)[0]]
z=lambda g,i:1+g*N+i
for g,n in enumerate((n1,n2)):
    for j in range(n):
        for i in range(N): nv+=1;x[g,j,i]=nv
    for i in range(N): S_.add_clause([-z(g,i)]+[x[g,j,i] for j in range(n)])
    for j in range(n):
        for i in range(N): S_.add_clause([-x[g,j,i],z(g,i)])
        for a,b in inc: S_.add_clause([-x[g,j,a],-x[g,j,b]])
if case=='II': perms=[q+p for p in itertools.permutations(range(2,6)) for q in ((0,1),(1,0))]
elif case=='I': perms=[(0,)+p+(5,) for p in itertools.permutations(range(1,5))]
else: perms=[(0,)+p for p in itertools.permutations(range(1,6))]
pm=[[idx[tuple(p[s[a]] for a in range(K))] for p in pats] for s in perms]
def addall(pos):
    seen=set()
    for m in pm:
        c=tuple(sorted([1+(v//N)*N+m[v%N] for v in pos]))
        if c not in seen: seen.add(c);S_.add_clause(list(c))
    return len(seen)
if len(sys.argv)<5:
  for g in (0,1):
    for a in range(K):
        for b in range(a): S_.add_clause([z(g,i) for i,p in enumerate(pats) if {p[a],p[b]}=={0,2}])
RNG=np.random.default_rng(0);AT=csr_matrix(A.T)
def cut(sup):
    ins=sorted(sup);outs=[v for v in range(2*N) if v not in sup]
    Aub=vstack([hstack([-AT[ins],csr_matrix((len(ins),len(outs)))]),hstack([-AT[outs],-identity(len(outs))])]).tocsr()
    Aeq=hstack([csr_matrix(D.T),csr_matrix((D.shape[1],len(outs)))]).tocsr()
    c=np.concatenate([np.zeros(R),np.ones(len(outs))+RNG.random(len(outs))*.3])
    r=linprog(c,A_ub=Aub,b_ub=np.zeros(2*N),A_eq=Aeq,b_eq=[-1]+[0]*(D.shape[1]-1),bounds=[(None,None)]*R+[(0,None)]*len(outs),method='highs')
    if r.status==2: return None
    assert r.status==0,r.message
    return r.x[:R]
def exact(y):
    for den in (1,2,3,4,6,12,24,60,120,720,5040):
        w=np.rint(y*den)
        if np.abs(w-y*den).max()<1e-6:
            w=w.astype(int)
            if w@b0==-den and not (w@Dr).any(): return w
    raise Exception('no rational')
it=0;t0=time.time();tot=0
while True:
    if not S_.solve(): print('UNSAT',n1,n2,case,it,tot,round(time.time()-t0,1)); break
    m=S_.get_model();sup={v for v in range(2*N) if m[v]>0}
    y=cut(sup)
    if y is None:
        print('SAT',n1,n2,case,it,tot,round(time.time()-t0,1))
        lam=linprog(np.concatenate([np.ones(2*N),np.zeros(D.shape[1]-1)]),A_eq=np.hstack([A,-Dr]),b_eq=b0,bounds=[(0,None) if v in sup else (0,0) for v in range(2*N)]+[(None,None)]*(D.shape[1]-1),method='highs')
        for g,n in enumerate((n1,n2)):
            for j in range(n):
                ch=sorted([i for i in range(N) if m[x[g,j,i]-1]>0],key=lambda i:-sum(pats[i]))
                print(g,j,' '.join(''.join('LNH'[c] for c in pats[i])+(':%g'%round(lam.x[g*N+i],3) if lam.x[g*N+i]>1e-7 else '') for i in ch))
        break
    w=exact(y);ya=w@A;neg=[v for v in range(2*N) if ya[v]<0]
    assert not any(v in sup for v in neg)
    tot+=addall(neg);it+=1
    if it%20==0: print(it,tot,len(neg),round(time.time()-t0,1),flush=True)
