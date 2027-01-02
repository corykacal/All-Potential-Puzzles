"""fixed demands. part = (circ, [tuple demand...]). contacts unknown. Ys: subsets of size<=2 first, then all if full."""
import sys,time,random
from itertools import product,combinations
from pysat.solvers import Solver
def P(s):
    r=[]
    for t in s.split():
        r.append(() if t=='.' else tuple(sorted(map(int,t))))
    return r
def solve(k,parts,limit=600,full=True,verbose=True,ncuts=60,seed=0,nocol=False):
    m=len(parts);circ=[p[0]=='o' for p in parts];pl=[P(p[1]) if isinstance(p[1],str) else p[1] for p in parts]
    S=Solver('cadical153');nv=0;col={}
    for a,b in combinations(range(m),2):
        for p in range(len(pl[a])):
            for q in range(len(pl[b])):
                nv+=1;col[a,p,b,q]=nv
                if nocol and (pl[a][p] or pl[b][q]): S.add_clause([-nv])
    leg={}
    mask=[[sum(1<<i for i in d) for d in q] for q in pl]
    def L(h):
        nonlocal nv
        if h not in leg:
            nv+=1;v=nv;leg[h]=v
            cs=[col[a,h[a],b,h[b]] for a,b in combinations(range(m),2)]
            for c in cs:S.add_clause([-v,-c])
            S.add_clause([v]+cs)
        return leg[h]
    freep=[[p for p in range(len(q)) if not q[p]] for q in pl]
    for h in product(*freep): S.add_clause([col[a,h[a],b,h[b]] for a,b in combinations(range(m),2)])
    dom={}
    def setup(Y):
        ym=sum(1<<i for i in Y)
        al=[[p for p in range(len(pl[b])) if not mask[b][p]&~ym] for b in range(m)]
        ps=[h for h in product(*al) if any(mask[b][h[b]] for b in range(m))]
        ix={h:n for n,h in enumerate(ps)}
        nb=[]
        for h in ps:
            r=set()
            for b in range(m):
                for d in (1,-1):
                    q=h[b]+d
                    if circ[b]:q%=len(pl[b])
                    elif not 0<=q<len(pl[b]):continue
                    g=h[:b]+(q,)+h[b+1:]
                    if g in ix and g!=h:r.add(ix[g])
            nb.append(list(r))
        vs=[L(h) for h in ps]
        dom[Y]=(ps,nb,vs)
    small=[Y for r in (1,2) for Y in combinations(range(k),r)]
    big=[Y for r in range(3,k+1) for Y in combinations(range(k),r)]
    for Y in small:
        setup(Y)
        if len(Y)==1:S.add_clause(dom[Y][2])
    t=time.time();it=0;active=list(small);rng=random.Random(seed)
    nclauses=0
    while True:
        it+=1
        if not S.solve():
            if verbose:print('UNSAT',k,[p[0]+':'+(p[1] if isinstance(p[1],str) else str(p[1])) for p in parts],'it',it,round(time.time()-t,1),flush=True)
            return None
        M=S.get_model()
        cuts=0
        order=active[:];rng.shuffle(order)
        for Y in order:
            ps,nb,vs=dom[Y]
            on=[M[v-1]>0 for v in vs]
            lab=[-1]*len(ps);comps=[]
            for s in range(len(ps)):
                if on[s] and lab[s]<0:
                    c=len(comps);C=[s];lab[s]=c
                    for u in C:
                        for w in nb[u]:
                            if on[w] and lab[w]<0:lab[w]=c;C.append(w)
                    comps.append(C)
            if len(comps)>1:
                for ci,C in enumerate(comps):
                    if len(comps)>2 and len(C)==max(map(len,comps)):continue
                    o=comps[(ci+1)%len(comps)]
                    # cut: boundary of C; shrink to part reachable from o
                    bd={w for u in C for w in nb[u]}-set(C)
                    oo=rng.choice(o);seen={oo};st=[oo];hit=set()
                    while st:
                        u=st.pop()
                        for w in nb[u]:
                            if w in bd:hit.add(w)
                            elif w not in seen:seen.add(w);st.append(w)
                    cl=[vs[w] for w in hit]
                    for u in rng.sample(C,min(3,len(C))):
                        S.add_clause([-vs[u],-vs[oo]]+cl);nclauses+=1
                    cuts+=1
                if cuts>ncuts:break
        if not cuts:
            if full and len(active)==len(small) and big:
                for Y in big:setup(Y)
                # new leg vars need a model: loop again
                active=small+big
                continue
            if verbose:print('SAT',k,parts,'it',it,round(time.time()-t,1),flush=True)
            return sorted(c for c in col if M[col[c]-1]>0)
        if time.time()-t>limit:
            if verbose:print('TIMEOUT',k,parts,'it',it,nclauses,flush=True)
            return 'timeout'
if __name__=='__main__':
    k=int(sys.argv[1]);lim=float(sys.argv[2]);parts=[(s[0],s[2:]) for s in sys.argv[3:]]
    r=solve(k,parts,lim)
    if r and r!='timeout':print(r)
