"""SAT: color-signed flows on v labels with prescribed branch graph H and rows."""
import sys, time
from itertools import combinations, permutations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

P,Q,R,S=(2,-1,0),(0,2,-1),(-1,0,2),(-1,-1,-1)

def build(v,H,edges=None,k=3,outside=None,sym=True):
    """H: {(a,b):row} net counts a->b with a<b, norm = degree. edges = total number of edges or None"""
    pool=IDPool(); cl=[]
    X={}
    for t in combinations(range(v),3):
        a,b,c=t
        vs=[]
        for col in range(k):
            for o in (0,1):
                X[t,col,o]=pool.id(('x',t,col,o)); vs.append(X[t,col,o])
        for p,q in combinations(vs,2): cl.append([-p,-q])
    def inc(a,b,col):
        out=[]
        for c in range(v):
            if c in(a,b): continue
            t=tuple(sorted((a,b,c)))
            cyc={(t[0],t[1]),(t[1],t[2]),(t[2],t[0])}
            out.append(X[t,col,0 if (a,b) in cyc else 1])
        return out
    used=[]
    U={}
    for a,b in combinations(range(v),2):
        if (a,b) in H:
            row=H[a,b]
            for col in range(k):
                r=row[col]
                for d,(p,q) in ((1,(a,b)),(-1,(b,a))):
                    need=max(0,r*d)
                    lits=inc(p,q,col)
                    if need==0:
                        cl+= [[-l] for l in lits]
                    elif need==1:
                        cl.append(lits); cl+=[[-x,-y] for x,y in combinations(lits,2)]
                    else:
                        enc=CardEnc.equals(lits,need,vpool=pool,encoding=EncType.seqcounter); cl+=enc.clauses
        else:
            u=pool.id(('u',a,b)); used.append(u); U[a,b]=u
            D=[]
            for p,q in ((a,b),(b,a)):
                al=[]
                for col in range(k):
                    d=pool.id(('d',p,q,col)); D.append(d)
                    lits=inc(p,q,col); al+=lits
                    cl.append([-d]+lits); cl+=[[d,-l] for l in lits]
                cl+=[[-x,-y] for x,y in combinations(al,2)]
                cl.append([-u]+[pool.id(('d',p,q,col)) for col in range(k)])
                cl+=[[u,-pool.id(('d',p,q,col))] for col in range(k)]
            for col in range(k):
                x,y=pool.id(('d',a,b,col)),pool.id(('d',b,a,col)); cl+=[[-x,y],[x,-y]]
    if edges is not None:
        enc=CardEnc.equals(used,edges-len(H),vpool=pool,encoding=EncType.seqcounter); cl+=enc.clauses
    return pool,cl,X,U

def rank(mat,p):
    m=[list(r) for r in mat]; r=0
    if not m: return 0
    for c in range(len(m[0])):
        piv=next((i for i in range(r,len(m)) if m[i][c]%p),None)
        if piv is None: continue
        m[r],m[piv]=m[piv],m[r]; iv=pow(m[r][c],-1,p); m[r]=[x*iv%p for x in m[r]]
        for i in range(len(m)):
            if i!=r and m[i][c]%p:
                f=m[i][c]; m[i]=[(x-f*y)%p for x,y in zip(m[i],m[r])]
        r+=1
    return r
BIG=2147483629
def report(tris):
    tris=[tuple(sorted(t)) for t in tris]
    E=sorted({p for t in tris for p in combinations(t,2)})
    ix={e:i for i,e in enumerate(E)}
    M=[]
    for a,b,c in tris:
        r=[0]*len(E); r[ix[a,b]]=1; r[ix[b,c]]=1; r[ix[a,c]]=-1; M.append(r)
    return dict(v=len({x for t in tris for x in t}),e=len(E),f=len(tris),r0=rank(M,BIG),r7=rank(M,7),
                minimal=all(rank(M[:i]+M[i+1:],7)==rank(M,7) for i in range(len(M))))
def solve(v,H,edges,name='cadical153',verbose=True,limit=20,**kw):
    pool,cl,X,U=build(v,H,edges,**kw)
    t0=time.time(); bad=0
    with Solver(name=name,bootstrap_with=cl) as s:
        while True:
            ok=s.solve()
            if not ok: return None,time.time()-t0,bad
            mod=set(l for l in s.get_model() if l>0)
            tr=[(t,c,o) for (t,c,o),x in X.items() if x in mod]
            rep=report([t for t,_,_ in tr])
            if rep['r0']==rep['f'] and rep['r7']<rep['r0']: return (tr,rep),time.time()-t0,bad
            bad+=1
            s.add_clause([-X[k] for k in tr])
            if bad>limit: return ('bad',rep),time.time()-t0,bad

def theta(rows,lens):
    """hubs 0,1; paths 0->1 with given lengths"""
    H={}; n=2
    for r,l in zip(rows,lens):
        path=[0]+list(range(n,n+l-1))+[1]; n+=l-1
        for a,b in zip(path,path[1:]):
            if a<b: H[a,b]=r
            else: H[b,a]=tuple(-x for x in r)
    return H,n
if __name__=='__main__':
    v,e=int(sys.argv[1]),int(sys.argv[2])
    for nm,rows in (('direct S',(S,P,Q,R)),('direct P',(P,Q,R,S))):
        H,h=theta(rows,(1,2,2,2))
        print(nm,v,e,solve(v,H,e),flush=True)
