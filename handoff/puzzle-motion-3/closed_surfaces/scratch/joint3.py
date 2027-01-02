# Parts with several stations, joint moves. stations list n_c.
import sys, time, random
sys.path.insert(0,'/home/user/swarm/closed_surfaces/scratch/pylib')
from itertools import combinations, product, permutations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
def subsets(n,mx=None):
    return [tuple(x for x in range(n) if m>>x&1) for m in range(1,1<<n)]
def types(N,maxD):
    k=len(N); out=[]
    for r in range(1,min(k,maxD)+1):
        for D in combinations(range(k),r):
            tr=[]
            for idx,c in enumerate(D):
                pr=[(a,b) for a in range(N[c]) for b in range(N[c]) if a!=b] if idx else [(a,b) for a in range(N[c]) for b in range(a+1,N[c])]
                tr.append(pr)
            O=[d for d in range(k) if d not in D]
            for t in product(*tr):
                for S in product(*[subsets(N[d]) for d in O]):
                    vs=set()
                    for o in product(*S):
                        v=[0]*k
                        for d,x in zip(O,o): v[d]=x
                        w=list(v)
                        for c,(a,b) in zip(D,t): v[c]=a; w[c]=b
                        vs.add(tuple(v)); vs.add(tuple(w))
                    out.append((D,t,dict(zip(O,S)),frozenset(vs)))
    return out
def cancross(t,u):
    D,a,S,V=t; E,b,R,W=u
    if set(D)&set(E): return False
    for d,(x,y) in zip(E,b):
        if x not in S[d] or y not in S[d]: return False
    for d,(x,y) in zip(D,a):
        if x not in R[d] or y not in R[d]: return False
    return bool(V&W)
class S3:
    def __init__(s,N,chi,maxD=3,seed=0,solver='cadical153',maxdeg=7,full=False,frac=1.0,copies=1,hexmin=0):
        rng=random.Random(seed); k=s.k=len(N); s.N=N; T=types(N,maxD)
        if frac<1: T=[t for t in T if rng.random()<frac]
        rng.shuffle(T); T=[t for t in T for _ in range(copies)]; s.w=T; n=len(T); s.n=n; s.cnt=n; cl=[]; s.y={}
        if copies==2: cl+=[[-(i+2),i+1] for i in range(0,n,2)]
        for i in range(n):
            for j in range(i+1,n):
                if cancross(T[i],T[j]):
                    s.cnt+=1; s.y[i,j]=s.y[j,i]=s.cnt; cl+=[[-s.cnt,i+1],[-s.cnt,j+1]]
        s.V=list(product(*[range(m) for m in N])); q={}
        for c,d in combinations(range(k),2):
            for a in range(N[c]):
                for b in range(N[d]):
                    s.cnt+=1; q[c,d,a,b]=s.cnt; q[d,c,b,a]=s.cnt
                    if full: cl.append([s.cnt])
        s.q=q; s.L={}
        for v in s.V:
            s.cnt+=1; s.L[v]=s.cnt; l=[q[c,d,v[c],v[d]] for c,d in combinations(range(k),2)]
            cl+=[[-s.cnt,x] for x in l]; cl.append([s.cnt]+[-x for x in l])
        cl.append(list(s.L.values()))
        for i,(D,t,S,vs) in enumerate(T):
            for (c,(a,b)) in zip(D,t):
                for (d,(e,f)) in zip(D,t):
                    if c<d: cl+=[[-(i+1),q[c,d,a,e]],[-(i+1),q[c,d,b,f]]]
                for d in S:
                    for x in S[d]: cl+=[[-(i+1),q[c,d,a,x]],[-(i+1),q[c,d,b,x]]]
        s.at={v:[i for i in range(n) if v in T[i][3]] for v in s.V}
        ex={}
        for v in s.V:
            for i in s.at[v]:
                nb=tuple(j for j in s.at[v] if (i,j) in s.y)
                if (i,nb) not in ex:
                    s.cnt+=1; e=ex[i,nb]=s.cnt; ys=[s.y[i,j] for j in nb]
                    if len(ys)<2: cl.append([-e])
                    elif len(ys)==2: cl+=[[-e,y] for y in ys]
                    else:
                        c=CardEnc.equals(lits=ys,bound=2,top_id=s.cnt,encoding=EncType.seqcounter); s.cnt=max(s.cnt,c.nv); cl+=[[-e]+list(x) for x in c.clauses]
                cl.append([-s.L[v],-(i+1),ex[i,nb]])
            cl.append([-s.L[v]]+[i+1 for i in s.at[v]])
        for i in range(n):
            M=[j for j in range(i+1,n) if (i,j) in s.y]
            for a,b in combinations(M,2):
                if (a,b) in s.y and (T[i][3]&T[a][3]&T[b][3]): cl.append([-s.y[i,a],-s.y[i,b],-s.y[a,b]])
        if chi is not None:
            flags=[]
            for v in s.V:
                A=[i+1 for i in s.at[v]]; J=maxdeg+1; cur={}
                for t,x in enumerate(A):
                    new={}
                    for j in range(1,min(t+1,J)+1):
                        s.cnt+=1; z=s.cnt; new[j]=z; p=cur.get(j); p1=cur.get(j-1) if j>1 else 'T'
                        if p: cl.append([-p,z])
                        if p1=='T': cl.append([-x,z]); cl.append([-z,x]+([p] if p else []))
                        else: cl.append([-x,-p1,z]); cl.append([-z,x]+([p] if p else [])); cl.append([-z,p1]+([p] if p else []))
                    cur=new
                if J in cur: cl.append([-s.L[v],-cur[J]])
                for j in range(5,J):
                    if j in cur: s.cnt+=1; f=s.cnt; flags.append(f); cl+=[[-f,cur[j]],[-f,s.L[v]],[f,-cur[j],-s.L[v]]]
            s.ok=len(flags)>=-4*chi
            if s.ok:
                c=CardEnc.equals(lits=flags,bound=-4*chi,top_id=s.cnt,encoding=EncType.seqcounter); s.cnt=max(s.cnt,c.nv); cl+=list(c.clauses)
        else: s.ok=True
        s.solver=Solver(name=solver,bootstrap_with=cl); s.ncl=len(cl); s.rng=rng
    def next(s):
        while True:
            if not s.solver.solve(): return None
            M=set(x for x in s.solver.get_model() if x>0); U=[i for i in range(s.n) if i+1 in M]
            LV=[v for v in s.V if s.L[v] in M]; bad=None
            for v in LV:
                A=[i for i in s.at[v] if i+1 in M]; lk={i:[j for j in A if (i,j) in s.y and s.y[i,j] in M] for i in A}
                seen={A[0]}; st=[A[0]]
                while st:
                    x=st.pop()
                    for z in lk[x]:
                        if z not in seen: seen.add(z); st.append(z)
                if len(seen)<len(A):
                    o=[i for i in A if i not in seen][0]; bad={-(o+1),-s.L[v]}
                    for x in seen:
                        for z in lk[x]: bad.add(-s.y[x,z])
                    break
            if bad: s.solver.add_clause(list(bad)); continue
            W=[s.w[i][:3] for i in U]; X=[(a,b) for a,b in combinations(range(len(U)),2) if (U[a],U[b]) in s.y and s.y[U[a],U[b]] in M]
            s.solver.add_clause([-(i+1) for i in U])
            return LV,W,X
def analyse(LV,W,X,k):
    """components with chi and orientability, from stations, joint moves, crossings"""
    LVs=set(LV); mv={v:{} for v in LV}
    for i,(D,t,S) in enumerate(W):
        for v in LV:
            if all(v[d] in S[d] for d in S):
                for sgn in (0,1):
                    if all(v[c]==x[sgn] for c,x in zip(D,t)):
                        w=list(v)
                        for c,x in zip(D,t): w[c]=x[1-sgn]
                        mv[v][i]=tuple(w)
    Xs={frozenset(x) for x in X}; seen=set(); out=[]
    for v0 in LV:
        if v0 in seen: continue
        st=[v0]; seen.add(v0); comp=[v0]
        while st:
            v=st.pop()
            for w in mv[v].values():
                if w not in seen: seen.add(w); st.append(w); comp.append(w)
        E=sum(len(mv[v]) for v in comp)//2; F=sum(1 for v in comp for a,b in combinations(mv[v],2) if frozenset((a,b)) in Xs)
        chi4=4*len(comp)-4*E+F
        # orientation: cyclic order at each vertex
        o={}
        def cyc(v):
            A=sorted(mv[v]); nb={a:[b for b in A if frozenset((a,b)) in Xs] for a in A}; c=[A[0],nb[A[0]][0]]
            while len(c)<len(A): c.append([z for z in nb[c[-1]] if z!=c[-2]][0])
            return c
        C={v:cyc(v) for v in comp}; o={v0:1}; st=[v0]; ori=True
        def nxt(v,a): c=C[v]; return c[(c.index(a)+1)%len(c)]
        while st:
            v=st.pop()
            for a,w in mv[v].items():
                # crossing edge a: square on left (next of a at v) should be on the other side (prev of a) at w
                b=nxt(v,a); same = (nxt(w,a)!=b)  # consistent if at w, b is previous
                t=o[v]*(1 if same else -1)
                if w in o:
                    if o[w]!=t: ori=False
                else: o[w]=t; st.append(w)
        out.append((chi4/4,ori,len(comp)))
    return out
if __name__=='__main__':
    N=tuple(map(int,sys.argv[1].split(','))); chi=int(sys.argv[2]); mD=int(sys.argv[3]); T=float(sys.argv[4]); seed=int(sys.argv[5]); full=sys.argv[6]=='1'; frac=float(sys.argv[7]); cp=int(sys.argv[8]) if len(sys.argv)>8 else 1; solver=sys.argv[9] if len(sys.argv)>9 else 'cadical153'
    t=time.time(); s=S3(N,chi,mD,seed,solver,7 if chi<-2 else 6,full,frac,cp); print(N,'chi',chi,'walls',s.n,'vars',s.cnt,'clauses',s.ncl,s.ok,round(time.time()-t,1),flush=True)
    r=s.next() if s.ok else None
    if r is None: print('unsat',round(time.time()-t,1))
    else: print('FOUND',analyse(*r,len(N)),r,round(time.time()-t,1))
