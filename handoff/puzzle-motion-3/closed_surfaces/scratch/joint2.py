# Two-station parts, joint moves, legal stations given by pair rules (variables). Exact curvature by per-vertex counters.
import sys, time, random
from joint import *
class S2:
    def __init__(s,k,chi,maxD=2,seed=0,solver='cadical153',maxdeg=7,full=False,minV=0,frac=1.0,conn=True):
        rng=random.Random(seed); s.k=k; T=types(k,maxD)
        if frac<1: T=[t for t in T if rng.random()<frac]
        rng.shuffle(T); s.w=T; n=len(T); s.n=n; s.cnt=n; cl=[]; s.y={}
        for i in range(n):
            for j in range(i+1,n):
                if cancross(T[i],T[j]):
                    s.cnt+=1; s.y[i,j]=s.y[j,i]=s.cnt; cl+=[[-s.cnt,i+1],[-s.cnt,j+1]]
        s.V=list(product((0,1),repeat=k)); q={}
        for c,d in combinations(range(k),2):
            for a in (0,1):
                for b in (0,1):
                    s.cnt+=1; q[c,d,a,b]=s.cnt; q[d,c,b,a]=s.cnt
                    if full: cl.append([s.cnt])
        s.q=q; s.L={}
        for v in s.V:
            s.cnt+=1; s.L[v]=s.cnt; l=[q[c,d,v[c],v[d]] for c,d in combinations(range(k),2)]
            cl+=[[-s.cnt,x] for x in l]; cl.append([s.cnt]+[-x for x in l])
        cl.append(list(s.L.values()))
        for i,(D,a,S,vs) in enumerate(T):
            A=dict(zip(D,a))
            for c in D:
                for d in D:
                    if c<d: cl+=[[-(i+1),q[c,d,A[c],A[d]]],[-(i+1),q[c,d,1-A[c],1-A[d]]]]
                for d in S:
                    for b in S[d]: cl+=[[-(i+1),q[c,d,A[c],b]],[-(i+1),q[c,d,1-A[c],b]]]
        s.at={v:[i for i in range(n) if v in T[i][3]] for v in s.V}
        ex={}
        for v in s.V:
            for i in s.at[v]:
                nb=tuple(j for j in s.at[v] if (i,j) in s.y)
                if (i,nb) not in ex:
                    s.cnt+=1; e=ex[i,nb]=s.cnt; ys=[s.y[i,j] for j in nb]
                    if len(ys)<2: cl.append([-e])
                    else:
                        # at most two: counter; at least two
                        c=CardEnc.equals(lits=ys,bound=2,top_id=s.cnt,encoding=EncType.seqcounter) if len(ys)>2 else None
                        if c is None: cl+=[[-e,y] for y in ys]
                        else: s.cnt=max(s.cnt,c.nv); cl+=[[-e]+list(x) for x in c.clauses]
                cl.append([-s.L[v],-(i+1),ex[i,nb]])
            cl.append([-s.L[v]]+[i+1 for i in s.at[v]])
        for i in range(n):
            N=[j for j in range(i+1,n) if (i,j) in s.y]
            for a,b in combinations(N,2):
                if (a,b) in s.y and (T[i][3]&T[a][3]&T[b][3]): cl.append([-s.y[i,a],-s.y[i,b],-s.y[a,b]])
        flags=[]
        for v in s.V:
            A=[i+1 for i in s.at[v]]; J=maxdeg+1; prev=[None]*(J+1)
            # prev[j] = var for at least j among processed
            cur={}
            for t,x in enumerate(A):
                new={}
                for j in range(1,min(t+1,J)+1):
                    s.cnt+=1; z=s.cnt; new[j]=z
                    p=cur.get(j); p1=cur.get(j-1) if j>1 else 'T'
                    # z <-> p or (x and p1)
                    if p: cl.append([-p,z])
                    if p1=='T': cl.append([-x,z]); cl.append([-z,x]+([p] if p else []))
                    else:
                        cl.append([-x,-p1,z]); cl.append([-z,x]+([p] if p else [])); cl.append([-z,p1]+([p] if p else []))
                cur=new
            if J in cur: cl.append([-s.L[v],-cur[J]])
            for j in range(5,J):
                if j in cur:
                    s.cnt+=1; f=s.cnt; flags.append(f); cl+=[[-f,cur[j]],[-f,s.L[v]],[f,-cur[j],-s.L[v]]]
        c=CardEnc.equals(lits=flags,bound=-4*chi,top_id=s.cnt,encoding=EncType.seqcounter); s.cnt=max(s.cnt,c.nv); cl+=list(c.clauses)
        s.solver=Solver(name=solver,bootstrap_with=cl); s.ncl=len(cl); s.rng=rng
    def solve(s,T):
        t0=time.time(); n=0
        while time.time()-t0<T:
            n+=1
            if not s.solver.solve(): return 'unsat',n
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
            return LV,W,X,n
        return 'time',n
if __name__=='__main__':
    k=int(sys.argv[1]); chi=int(sys.argv[2]); mD=int(sys.argv[3]); T=float(sys.argv[4]); seed=int(sys.argv[5]); full=sys.argv[6]=='1'; frac=float(sys.argv[7]); solver=sys.argv[8] if len(sys.argv)>8 else 'cadical153'
    t=time.time(); s=S2(k,chi,mD,seed,solver,7 if chi<-2 else 6,full,frac=frac); print('k',k,'chi',chi,'walls',s.n,'vars',s.cnt,'clauses',s.ncl,round(time.time()-t,1),flush=True)
    r=s.solve(T); print(r if r[0] in('unsat','time') else (len(r[0]),len(r[1]),r), round(time.time()-t,1))
