# joint-move search with a symmetry: perm of parts and of stations
import sys, time
from joint3 import *
import joint3
class S4(S3):
    pass
def canon(D,t,S):
    o=sorted(range(len(D)),key=lambda i:D[i]); D=tuple(D[i] for i in o); t=[t[i] for i in o]
    if t[0][0]>t[0][1]: t=[(b,a) for a,b in t]
    return (D,tuple(t),tuple(sorted((d,tuple(sorted(x))) for d,x in S.items())))
def run(N,chi,mD,seed,full,frac,partperm,stperm,T,solver='cadical153',maxdeg=7):
    # partperm[c] = image part, stperm[c][a] = image station
    t0=time.time(); 
    # restrict types to union of orbits if frac<1
    rng=random.Random(seed); allT=types(N,mD); key={canon(*t[:3]):t for t in allT}
    def img(k):
        D,t,S=k; return canon([partperm[c] for c in D],[(stperm[c][a],stperm[c][b]) for c,(a,b) in zip(D,t)],{partperm[d]:tuple(stperm[d][x] for x in xs) for d,xs in S})
    orb={}; keep=[]
    for k in key:
        if k in orb: continue
        o=[k]; x=img(k)
        while x!=k: o.append(x); x=img(x)
        for x in o: orb[x]=k
        if rng.random()<frac: keep+=o
    old=joint3.types; joint3.types=lambda N,m:[key[k] for k in keep]
    s=S3(N,chi,mD,seed,solver,maxdeg,full,1.0,1); joint3.types=old
    idx={canon(*t[:3]):i for i,t in enumerate(s.w)}; im=[idx[img(canon(*t[:3]))] for t in s.w]
    for i in range(s.n):
        s.solver.add_clause([-(i+1),im[i]+1]); s.solver.add_clause([(i+1),-(im[i]+1)])
    for (i,j),y in s.y.items():
        if i<j:
            z=s.y.get((im[i],im[j]))
            s.solver.add_clause([-y,z]); s.solver.add_clause([y,-z])
    k=len(N)
    for c,d in combinations(range(k),2):
        for a in range(N[c]):
            for b in range(N[d]):
                u=s.q[c,d,a,b]; w=s.q[partperm[c],partperm[d],stperm[c][a],stperm[d][b]]
                s.solver.add_clause([-u,w]); s.solver.add_clause([u,-w])
    print(N,chi,'walls',s.n,'vars',s.cnt,'clauses',s.ncl,s.ok,round(time.time()-t0,1),flush=True)
    r=s.next() if s.ok else None
    if r is None: print('unsat',round(time.time()-t0,1)); return None
    print('FOUND',analyse(*r,len(N)),r,round(time.time()-t0,1),flush=True); return r
if __name__=='__main__':
    which=sys.argv[1]; seed=int(sys.argv[2]); frac=float(sys.argv[3]); mD=int(sys.argv[4]); full=sys.argv[5]=='1'; chi=int(sys.argv[6]) if len(sys.argv)>6 else -3
    I=lambda n:list(range(n))
    if which=='r322': run((3,2,2,2),chi,mD,seed,full,frac,[0,2,3,1],[[1,2,0],I(2),I(2),I(2)],50)
    if which=='c222': run((2,2,2),chi,mD,seed,full,frac,[1,2,0],[I(2)]*3,50)
    if which=='c333': run((3,3,3),chi,mD,seed,full,frac,[1,2,0],[I(3)]*3,50)
    if which=='r33': run((3,3),chi,mD,seed,full,frac,[0,1],[[1,2,0],[1,2,0]],50)
    if which=='r332': run((3,3,2),chi,mD,seed,full,frac,[0,1,2],[[1,2,0],[1,2,0],I(2)],50)
    if which=='r333': run((3,3,3),chi,mD,seed,full,frac,[0,1,2],[[1,2,0],[1,2,0],[1,2,0]],50)
    if which=='r4': run((4,4,4),chi,mD,seed,full,frac,[1,2,0],[I(4)]*3,50)
