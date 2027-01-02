# Two-station parts, joint moves. Search for closed surfaces with given Euler characteristic.
import sys, time, random
sys.path.insert(0,'/home/user/swarm/closed_surfaces/scratch/pylib')
from itertools import combinations, product
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
def types(k,maxD=None):
    out=[]
    for r in range(1,(maxD or k)+1):
        for D in combinations(range(k),r):
            for pat in product((0,1),repeat=r-1):
                a=dict(zip(D,(0,)+pat))
                O=[d for d in range(k) if d not in D]
                for S in product(((0,1),(0,),(1,)),repeat=len(O)):
                    vs=[]
                    for o in product(*S):
                        v=[0]*k
                        for d,x in zip(O,o): v[d]=x
                        for d in D: v[d]=a[d]
                        w=[1-v[d] if d in a else v[d] for d in range(k)]
                        vs+= [tuple(v),tuple(w)]
                    out.append((D,tuple(a[d] for d in D),dict(zip(O,S)),frozenset(vs)))
    return out
def cancross(t,u):
    D,_,S,V=t; E,_,R,W=u
    if set(D)&set(E): return False
    if any(len(S[d])<2 for d in E) or any(len(R[d])<2 for d in D): return False
    return bool(V&W)
class Search:
    def __init__(s,k,chi,copies=1,maxD=None,seed=0,solver='cadical153',maxdeg=8,verts=None):
        s.k=k; T=types(k,maxD); s.w=[t for t in T for _ in range(copies if True else 1)]; n=len(s.w); s.cnt=n
        s.rng=random.Random(seed); cl=[]; s.y={}
        for i in range(n):
            for j in range(i+1,n):
                if cancross(s.w[i],s.w[j]):
                    s.cnt+=1; s.y[i,j]=s.y[j,i]=s.cnt; cl+=[[-s.cnt,i+1],[-s.cnt,j+1]]
        if copies==2:
            for i in range(0,n,2): cl.append([-(i+2),i+1])
        s.V=list(product((0,1),repeat=k)); s.at={v:[i for i in range(n) if v in s.w[i][3]] for v in s.V}
        seen=set()
        for v in s.V:
            A=s.at[v]
            for i in A:
                nb=tuple(j for j in A if (i,j) in s.y)
                if (i,nb) in seen: continue
                seen.add((i,nb))
                ys=[s.y[i,j] for j in nb]
                # used(i) -> exactly two
                if len(ys)<2: cl.append([-(i+1)]); continue
                c=CardEnc.equals(lits=ys,bound=2,top_id=s.cnt,encoding=EncType.seqcounter) if len(ys)>2 else None
                if c is None: cl+= [[-(i+1),y] for y in ys]
                else:
                    s.cnt=max(s.cnt,c.nv)
                    cl+=[[-(i+1)]+list(x) for x in c.clauses]
            cl.append([i+1 for i in A])
        # no triangles
        for i in range(n):
            N=[j for j in range(i+1,n) if (i,j) in s.y]
            for a,b in combinations(N,2):
                if (a,b) in s.y and (s.w[i][3]&s.w[a][3]&s.w[b][3]): cl.append([-s.y[i,a],-s.y[i,b],-s.y[a,b]])
        if chi is not None:
            tot=2*2**k-2*chi; l=[i+1 for i in range(n) for _ in range(len(s.w[i][3])//2)]
            # use distinct aliases for repeated literals
            al=[]
            for x in l:
                s.cnt+=1; al.append(s.cnt); cl+=[[-s.cnt,x],[s.cnt,-x]]
            c=CardEnc.equals(lits=al,bound=tot,top_id=s.cnt,encoding=EncType.totalizer if len(al)<400 else EncType.seqcounter)
            s.cnt=max(s.cnt,c.nv); cl+=list(c.clauses)
        s.solver=Solver(name=solver,bootstrap_with=cl); s.n=n; s.ncl=len(cl)
    def check(s,m):
        M=set(x for x in m if x>0); U=[i for i in range(s.n) if i+1 in M]
        for v in s.V:
            A=[i for i in s.at[v] if i+1 in M]; lk={i:[j for j in A if (i,j) in s.y and s.y[i,j] in M] for i in A}
            seen={A[0]}; st=[A[0]]
            while st:
                x=st.pop()
                for z in lk[x]:
                    if z not in seen: seen.add(z); st.append(z)
            if len(seen)<len(A):
                o=[i for i in A if i not in seen][0]
                cl={-(o+1)}
                for x in seen:
                    for z in lk[x]: cl.add(-s.y[x,z])
                return list(cl),None
        return None,U
    def solve(s,T):
        t0=time.time(); n=0
        while time.time()-t0<T:
            n+=1
            r=s.solver.solve()
            if not r: return 'unsat',n
            m=s.solver.get_model(); c,U=s.check(m)
            if c: s.solver.add_clause(c); continue
            M=set(x for x in m if x>0)
            return [s.w[i][:3] for i in U],[(a,b) for a,b in combinations(range(len(U)),2) if (U[a],U[b]) in s.y and s.y[U[a],U[b]] in M],n
        return 'time',n
def connected(k,U):
    V=list(product((0,1),repeat=k)); seen={V[0]}; st=[V[0]]
    while st:
        v=st.pop()
        for D,a,S in U:
            x=tuple(v[d] for d in D)
            if (x==a or x==tuple(1-t for t in a)) and all(v[d] in S[d] for d in S):
                w=tuple(1-v[d] if d in D else v[d] for d in range(k))
                if w not in seen: seen.add(w); st.append(w)
    return len(seen)==len(V)
if __name__=='__main__':
    k=int(sys.argv[1]); chi=int(sys.argv[2]); cp=int(sys.argv[3]); T=float(sys.argv[4]); mD=int(sys.argv[5]) if len(sys.argv)>5 else None
    t=time.time(); s=Search(k,chi,cp,mD); print('k',k,'chi',chi,'walls',s.n,'vars',s.cnt,'clauses',s.ncl,round(time.time()-t,1),flush=True)
    r=s.solve(T); print(r if r[0] in('unsat','time') else (len(r[0]),r), round(time.time()-t,1))
    if r[0] not in('unsat','time'): print('connected',connected(k,r[0]))
