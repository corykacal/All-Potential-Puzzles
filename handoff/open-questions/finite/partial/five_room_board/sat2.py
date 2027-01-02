"""Contact form. Every legal pose has one of n labels (or is unreachable if junk), labels are trees,
each pair of labels touches in exactly one step. Necessary for a reading by K_n.
sat2.py n W H [-j junk] [-s seed] [-L levels] [--cad name] [-t sec]"""
import sys, itertools, time, random, argparse
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
class Enc:
    def __init__(s,W,H,n,L=3,junk=False,flips=True,seed=0,edges=None,rows=None,cols=None,strict=False):
        s.W,s.H,s.n,s.L=W,H,n,L; s.cnt=0; s.cl=[]
        E=s.E=list(itertools.combinations(range(n),2)) if edges is None else edges
        X=range(W);Y=range(H);Z=range(L);new=s.new;add=s.cl.append
        A=s.A={(x,k):new() for x in X for k in Z};B=s.B={(y,k):new() for y in Y for k in Z}
        R=s.R={(x,y):new() for x in X for y in Y}
        # scan order: along the longer side first
        pos=s.pos=[(x,y,k) for x in X for y in Y for k in Z] if W>=H else [(x,y,k) for y in Y for x in X for k in Z]
        P=s.P={p:new() for p in pos}
        for (x,y,k) in pos:
            p=P[x,y,k]; add([-p,A[x,k]]);add([-p,B[y,k]]);add([-p,R[x,y]]);add([p,-A[x,k],-B[y,k],-R[x,y]])
        def up(p,i):
            q=list(p);q[i]+=1;q=tuple(q);return q if q in P else None
        for p in pos:
            for i,j in ((0,1),(0,2),(1,2)):
                a=up(p,i);b=up(p,j)
                if a and b: add([-P[p],-P[a],-P[b],-P[up(a,j)]])
        l=s.l={(p,i):new() for p in pos for i in range(n)}
        for p in pos:
            ls=[l[p,i] for i in range(n)]
            for v in ls: add([-v,P[p]])
            for a,b in itertools.combinations(ls,2): add([-a,-b])
            if not junk: add([-P[p]]+ls)
        steps=s.steps=[(p,up(p,i)) for p in pos for i in range(3) if up(p,i)]
        par=s.par={}; nb=s.nb={p:[] for p in pos}; con={e:[] for e in E}
        for p,q in steps:
            par[p,q]=new();par[q,p]=new();nb[p].append(q);nb[q].append(p)
            add([-par[p,q],-par[q,p]])
            for a,b in ((p,q),(q,p)):
                for i in range(n):
                    add([-par[a,b],-l[a,i],l[b,i]])
                    if junk: add([-l[a,i],-P[b]]+[l[b,j] for j in range(n)])
                if junk: add([-par[a,b]]+[l[a,i] for i in range(n)])
                else: add([-par[a,b],P[a]])
            for i in range(n): add([-l[p,i],-l[q,i],par[p,q],par[q,p]])
            for (i,j) in itertools.combinations(range(n),2):
                if (i,j) in E:
                    v=new(); con[i,j].append(v)
                    add([-l[p,i],-l[q,j],v]);add([-l[p,j],-l[q,i],v])
                    add([-v,l[p,i],l[p,j]]);add([-v,l[q,i],l[q,j]]);add([-v,l[p,i],l[q,i]]);add([-v,l[p,j],l[q,j]])
                else: add([-l[p,i],-l[q,j]]);add([-l[p,j],-l[q,i]])
        root={(p,i):new() for p in pos for i in range(n)}
        for p in pos:
            ps=[par[p,q] for q in nb[p]]
            for a,b in itertools.combinations(ps,2): add([-a,-b])
            for i in range(n):
                add([-root[p,i],l[p,i]]); add([-l[p,i],root[p,i]]+ps)
                for a in ps: add([-root[p,i],-a])
        for i in range(n):
            ls=[root[p,i] for p in pos]; add(ls); s.amo(ls)
        for e in E: add(con[e]); s.amo(con[e])
        if edges is None:
            prev=[None]*n
            for p in pos:
                cur=[]
                for i in range(n):
                    t=l[p,i]
                    if i>0: add([-t]+([prev[i-1]] if prev[i-1] else []))
                    if prev[i] is None: cur.append(t)
                    else:
                        v=new();cur.append(v);add([-v,t,prev[i]]);add([v,-t]);add([v,-prev[i]])
                prev=cur
                # the root of a label is its first pose
                for i in range(n): pass
        if flips:
            s.lexle([A[x,k] for x in X for k in Z],[A[W-1-x,k] for x in X for k in Z])
            s.lexle([B[y,k] for y in Y for k in Z],[B[H-1-y,k] for y in Y for k in Z])
            s.lexle([B[y,0] for y in Y]+[A[x,0] for x in X],[B[y,L-1] for y in Y]+[A[x,L-1] for x in X]) if False else None
        if rows:
            for y in Y:
                for k in Z: add([B[y,k] if rows[k]>>y&1 else -B[y,k]])
        if cols:
            for x in X:
                for k in Z: add([A[x,k] if cols[k]>>x&1 else -A[x,k]])
        if strict:
            Hd={p:new() for p in pos}; Ds={p:new() for p in pos}; s.Hd=Hd
            K={}
            for t,(p,q) in enumerate(steps):
                c=new(); K[p,q]=K[q,p]=c
                for e in E: add([-con[e][t],c])
                add([-c,Hd[p],Hd[q]])
                add([-c,-Ds[p]]); add([-c,-Ds[q]])
            for p in pos:
                for i in range(n): add([-Hd[p],-root[p,i]])
                for q in nb[p]:
                    add([-par[q,p],-Hd[p],Ds[q]]); add([-par[q,p],-Ds[p],Ds[q]])
                for q,r in itertools.combinations(nb[p],2): add([-Hd[p],-K[p,q],-K[p,r]])
    def new(s): s.cnt+=1; return s.cnt
    def lexle(s,a,b):
        e=None
        for u,v in zip(a,b):
            if u==v: continue
            s.cl.append([-u,v]+([-e] if e else []))
            f=s.new(); s.cl.append([f]+([-e] if e else [])+[u,v]); s.cl.append([f]+([-e] if e else [])+[-u,-v])
            e=f
    def amo(s,lits):
        c=CardEnc.atmost(lits=lits,bound=1,top_id=s.cnt,encoding=EncType.seqcounter if len(lits)>6 else EncType.pairwise)
        s.cnt=max(s.cnt,c.nv); s.cl.extend(c.clauses)
    def solver(s,name='cadical153'): return Solver(name=name,bootstrap_with=s.cl)
    def run(s,S,assump=[]):
        it=0
        while True:
            it+=1
            r=S.solve(assumptions=assump)
            if not r: return None
            M=S.get_model(); val=lambda v:M[v-1]>0
            pa={p:q for p in s.pos for q in s.nb[p] if val(s.par[p,q])}
            state={};cyc=[]
            for p in s.pos:
                path=[];q=p
                while q is not None and q not in state: state[q]=p;path.append(q);q=pa.get(q)
                if q is not None and state.get(q)==p and q in path: cyc.append(path[path.index(q):])
            if not cyc:
                return dict(A=[[k for k in range(s.L) if val(s.A[x,k])] for x in range(s.W)],B=[[k for k in range(s.L) if val(s.B[y,k])] for y in range(s.H)],
                  R=[[int(val(s.R[x,y])) for x in range(s.W)] for y in range(s.H)],lab={p:next((i for i in range(s.n) if val(s.l[p,i])),-1) for p in s.pos if val(s.P[p])})
            for c in cyc:
                for d in (c,c[::-1]): S.add_clause([-s.par[d[t],d[(t+1)%len(d)]] for t in range(len(d))])
def show(o,W,H,L=3):
    print('cols',' '.join(''.join(map(str,a)) for a in o['A']))
    for y in reversed(range(H)):
        print(''.join('.' if o['R'][y][x] else '#' for x in range(W)),' ',''.join(map(str,o['B'][y])).ljust(L),'  ',
          '   '.join(' '.join(str(o['lab'].get((x,y,k),'-')).replace('-1','j') for x in range(W)) for k in range(L)))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('n',type=int);ap.add_argument('W',type=int);ap.add_argument('H',type=int)
    ap.add_argument('-j',action='store_true');ap.add_argument('-L',type=int,default=3);ap.add_argument('--cad',default='cadical153');ap.add_argument('--nf',action='store_true');ap.add_argument('--strict',action='store_true')
    a=ap.parse_args();t=time.time()
    e=Enc(a.W,a.H,a.n,a.L,a.j,not a.nf,strict=a.strict); S=e.solver(a.cad); o=e.run(S)
    print(a.W,a.H,a.n,'junk' if a.j else '', 'SAT' if o else 'UNSAT',f'{time.time()-t:.1f}s',e.cnt,len(e.cl),flush=True)
    if o: show(o,a.W,a.H,a.L)
