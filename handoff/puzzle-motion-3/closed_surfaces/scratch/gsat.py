# SAT search: parts on graphs, pair rules, every link a circle. Looks for nonorientable closed surfaces.
import sys, itertools, time, random
sys.path.insert(0,'/home/user/swarm/closed_surfaces/scratch/pylib')
from pysat.solvers import Solver
from itertools import product, combinations

def graph(name):
    if name[0]=='X':
        h,e=name[1:].split(':'); D='0123456789abcdefghij'; return int(h),[(D.index(x[0]),D.index(x[1])) for x in e.split('.')]
    if name[0]=='H': # hexagon plus paths: H03.2 = hexagon with a path of 2 edges from 0 to 3
        n=6; e=[(i,(i+1)%6) for i in range(6)]
        for w in name[1:].split('+'):
            if not w: continue
            a,b,l=int(w[0]),w[1],int(w[2:]); prev=a
            for k in range(l-1 if b!='x' else l): e.append((prev,n)); prev=n; n+=1
            if b!='x': e.append((prev,int(b)))
        return n,e
    if name[0]=='P': n=int(name[1:]); return n,[(i,i+1) for i in range(n-1)]
    if name[0]=='C': n=int(name[1:]); return n,[(i,(i+1)%n) for i in range(n)]
    if name[0]=='K' and ',' in name:
        a,b=map(int,name[1:].split(',')); return a+b,[(i,a+j) for i in range(a) for j in range(b)]
    if name[0]=='K': n=int(name[1:]); return n,list(combinations(range(n),2))
    if name=='T2': # tripod with legs of length 2
        return 7,[(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)]
    if name=='Q': return 8,[(a,a^(1<<k)) for a in range(8) for k in range(3) if a<a^(1<<k)]
    if name[0]=='S': # subdivided
        n,e=graph(name[1:]); return n+len(e),[x for k,(a,b) in enumerate(e) for x in ((a,n+k),(n+k,b))]
    raise ValueError(name)

class M:
    def __init__(s,names,seed=0,solver='cadical153'):
        s.g=[graph(x) for x in names]; s.N=len(names); N=s.N
        s.adj=[[[] for _ in range(n)] for n,e in s.g]
        for i,(n,e) in enumerate(s.g):
            for a,b in e: s.adj[i][a].append(b); s.adj[i][b].append(a)
        s.cnt=0; s.cl=[]; s.R={}; s.L={}
        for i,j in combinations(range(N),2):
            for a in range(s.g[i][0]):
                for b in range(s.g[j][0]): s.R[i,j,a,b]=s.new()
        s.pts=list(product(*[range(n) for n,e in s.g]))
        for p in s.pts:
            v=s.new(); s.L[p]=v
            l=[s.R[i,j,p[i],p[j]] for i,j in combinations(range(N),2)]
            for x in l: s.cl.append([-v,x])
            s.cl.append([v]+[-x for x in l])
        s.cellv={}
        # edges
        for i in range(N):
            for (a,b) in s.g[i][1]:
                for q in product(*[range(s.g[k][0]) if k!=i else (0,) for k in range(N)]):
                    c=list(q); c[i]=(a,b); s.cell(tuple(c))
        for i,j in combinations(range(N),2):
            for ea in s.g[i][1]:
                for eb in s.g[j][1]:
                    for q in product(*[range(s.g[k][0]) if k not in (i,j) else (0,) for k in range(N)]):
                        c=list(q); c[i]=ea; c[j]=eb; s.cell(tuple(c))
        for tr in combinations(range(N),3):
            for es in product(*[s.g[k][1] for k in tr]):
                for q in product(*[range(s.g[k][0]) if k not in tr else (0,) for k in range(N)]):
                    c=list(q)
                    for k,e in zip(tr,es): c[k]=e
                    s.cl.append([-s.L[x] for x in product(*[y if isinstance(y,tuple) else (y,) for y in c])])
        # each edge in exactly two squares
        for c,v in list(s.cellv.items()):
            d=[k for k in range(N) if isinstance(c[k],tuple)]
            if len(d)!=1: continue
            nb=[]
            for j in range(N):
                if j==d[0]: continue
                for y in s.adj[j][c[j]]:
                    cc=list(c); cc[j]=(c[j],y) if (c[j],y) in s.eset(j) else (y,c[j]); nb.append(s.cellv[tuple(cc)])
            for T in combinations(nb,3): s.cl.append([-x for x in T])
            if len(nb)<2: s.cl.append([-v])
            else:
                for T in combinations(nb,len(nb)-1): s.cl.append([-v]+list(T))
        for p in s.pts:
            es=[s.cellv[s.ed(p,i,y)] for i in range(N) for y in s.adj[i][p[i]]]
            s.cl.append([-s.L[p]]+es)
        s.solver=Solver(name=solver,bootstrap_with=s.cl)
        s.rng=random.Random(seed)
    def eset(s,j):
        if not hasattr(s,'es'): s.es=[set(e) for n,e in s.g]
        return s.es[j]
    def ed(s,p,i,y):
        c=list(p); c[i]=(p[i],y) if (p[i],y) in s.eset(i) else (y,p[i]); return tuple(c)
    def new(s): s.cnt+=1; return s.cnt
    def cell(s,c):
        v=s.new(); s.cellv[c]=v
        cs=[s.L[x] for x in product(*[y if isinstance(y,tuple) else (y,) for y in c])]
        for x in cs: s.cl.append([-v,x])
        s.cl.append([v]+[-x for x in cs])
    def sq(s,p,i,y,j,z):
        c=list(p); c[i]=(p[i],y) if (p[i],y) in s.eset(i) else (y,p[i]); c[j]=(p[j],z) if (p[j],z) in s.eset(j) else (z,p[j]); return tuple(c)
    def analyse(s,model):
        ms=set(x for x in model if x>0)
        P=[p for p in s.pts if s.L[p] in ms]
        bad=[]
        nbr={}
        for p in P:
            mv=[(i,y) for i in range(s.N) for y in s.adj[i][p[i]] if s.cellv[s.ed(p,i,y)] in ms]
            lk={m:[n for n in mv if n[0]!=m[0] and s.cellv[s.sq(p,*m,*n)] in ms] for m in mv}
            # cycle from first
            comp=[mv[0]]; seen={mv[0]}
            while comp:
                m=comp.pop()
                for n in lk[m]:
                    if n not in seen: seen.add(n); comp.append(n)
            if len(seen)<len(mv):
                other=[m for m in mv if m not in seen][0]
                cl=set()
                for m in seen:
                    for n in lk[m]: cl.add(-s.cellv[s.sq(p,*m,*n)])
                cl.add(-s.cellv[s.ed(p,*other)])
                bad.append(list(cl))
            nbr[p]=mv
        if bad: return bad,None
        # components
        squares={}
        for c,v in s.cellv.items():
            d=[k for k in range(s.N) if isinstance(c[k],tuple)]
            if len(d)==2 and v in ms: squares[c]=d
        comps=[]; seen=set()
        for p0 in P:
            if p0 in seen: continue
            st=[p0]; seen.add(p0); comp=[p0]
            while st:
                p=st.pop()
                for i,y in nbr[p]:
                    q=p[:i]+(y,)+p[i+1:]
                    if q not in seen: seen.add(q); st.append(q); comp.append(q)
            comps.append(comp)
        out=[]
        for comp in comps:
            cs=set(comp); V=len(comp); E=sum(len(nbr[p]) for p in comp)//2
            sqs=[c for c in squares if tuple(x[0] if isinstance(x,tuple) else x for x in c) in cs]
            F=len(sqs)
            # orientation: each square oriented by (i<j); edges shared
            byedge={}
            for c in sqs:
                i,j=squares[c]
                a,b=c[i]; u,w=c[j]
                # boundary: (a,u)->(b,u)->(b,w)->(a,w)
                def e(ci,cj,sg):
                    cc=list(c); cc[i]=ci; cc[j]=cj; byedge.setdefault(tuple(cc),[]).append((c,sg))
                e((a,b),u,1); e(b,(u,w),1); e((a,b),w,-1); e(a,(u,w),-1)
            adj={}
            for ee,l in byedge.items():
                (c1,s1),(c2,s2)=l
                adj.setdefault(c1,[]).append((c2,-s1*s2)); adj.setdefault(c2,[]).append((c1,-s1*s2))
            o={sqs[0]:1}; st=[sqs[0]]; ori=True
            while st:
                c=st.pop()
                for d,t in adj[c]:
                    if d not in o: o[d]=o[c]*t; st.append(d)
                    elif o[d]!=o[c]*t: ori=False
            out.append((V-E+F,ori,V))
        return None,out
    def rules(s,model):
        ms=set(x for x in model if x>0)
        P=[p for p in s.pts if s.L[p] in ms]
        r={}
        for i,j in combinations(range(s.N),2):
            r[i,j]=sorted({(p[i],p[j]) for p in P})
        return r
    def run(s,T=40,extra=(),restarts=10**9,verbose=True,maxchi=-99):
        t0=time.time(); stat={}
        for c in extra: s.solver.add_clause(c)
        n=0
        s.solver.add_clause([s.L[p] for p in s.pts])
        while time.time()-t0<T:
            n+=1
            if not s.solver.solve(): print('UNSAT after',n); break
            m=s.solver.get_model()
            bad,out=s.analyse(m)
            if bad:
                for c in bad: s.solver.add_clause(c)
                continue
            key=tuple(sorted((a,b) for a,b,_ in out))
            if key not in stat:
                stat[key]=1
                if verbose: print(round(time.time()-t0,1),sorted(out),flush=True)
                if any(not b for a,b,_ in out):
                    print('NONORIENTABLE',out,s.rules(m),flush=True)
            else: stat[key]+=1
            # block this solution's legal set (projected): forbid superset? use block on random subset of L
            lits=[-x if x in set(m) else x for x in s.R.values()]
            s.solver.add_clause([(-v if m[v-1]>0 else v) for v in s.R.values()])
            # random re-phasing
            try: s.solver.set_phases([v if s.rng.random()<0.5 else -v for v in s.R.values()])
            except Exception: pass
        return stat

if __name__=='__main__':
    names=sys.argv[1].split('/'); T=float(sys.argv[2]) if len(sys.argv)>2 else 40
    seed=int(sys.argv[3]) if len(sys.argv)>3 else 0
    solver=sys.argv[4] if len(sys.argv)>4 else 'glucose4'
    t=time.time(); m=M(names,seed,solver); print('built',m.cnt,len(m.cl),round(time.time()-t,1),flush=True)
    st=m.run(T); print(len(st),{k:v for k,v in list(st.items())[:20]})
