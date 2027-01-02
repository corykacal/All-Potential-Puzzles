"""search: embedded theta (or K4...) in N1xN2xN3 node lattice whose three shadows are forests. CEGAR on shadow cycles."""
import sys,itertools,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def solve(dims,paths=3,limit=600,verbose=True,block_extra=False):
    nx,ny,nz=dims
    nodes=list(itertools.product(range(nx),range(ny),range(nz)))
    vid=itertools.count(1)
    F={}   # shadow edges: key (plane, a, b) with a<b 2d nodes
    def sh(plane,a,b):
        k=(plane,)+tuple(sorted((a,b)))
        if k not in F:F[k]=next(vid)
        return F[k]
    E={}   # 3d edges
    for p in nodes:
        for i in range(3):
            q=list(p);q[i]+=1;q=tuple(q)
            if q[i]<dims[i]:E[p,q]=i
    s=Cadical153()
    col={}
    for (p,q),i in E.items():
        for k in range(paths): col[p,q,k]=next(vid)
        planes=[(0,1),(0,2),(1,2)]
        for pi,(a,b) in enumerate(planes):
            if i in(a,b):
                f=sh(pi,(p[a],p[b]),(q[a],q[b]))
                for k in range(paths): s.add_clause([-col[p,q,k],f])
        for k in range(paths):
            for l in range(k): s.add_clause([-col[p,q,k],-col[p,q,l]])
    inc={p:[] for p in nodes}
    for e in E: inc[e[0]].append(e);inc[e[1]].append(e)
    U={p:next(vid) for p in nodes};W={p:next(vid) for p in nodes}
    s.add_clause(list(U.values()));s.add_clause(list(W.values()))
    for D in(U,W):
        for p,q in itertools.combinations(nodes,2): s.add_clause([-D[p],-D[q]])
    for p in nodes: s.add_clause([-U[p],-W[p]])
    # node p used by colour k: on[p,k]
    for p in nodes:
        on=[next(vid) for k in range(paths)]
        for k in range(paths):
            L=[col[e[0],e[1],k] for e in inc[p]]
            # degree in colour k: 0/2 normally, 1 if U or W
            for x in L:s.add_clause([-x,on[k]])
            s.add_clause([-on[k]]+L)
            for a,b,c in itertools.combinations(L,3): s.add_clause([-a,-b,-c])
            for a in L:
                s.add_clause([-a,U[p],W[p]]+[b for b in L if b!=a])
            for T in(U,W):
                s.add_clause([-T[p],on[k]])
                for a,b in itertools.combinations(L,2): s.add_clause([-T[p],-a,-b])
        for k in range(paths):
            for l in range(k): s.add_clause([-on[k],-on[l],U[p],W[p]])
    t0=time.time();it=0
    while True:
        if time.time()-t0>limit: return 'timeout',it
        if not s.solve(): return None,it
        it+=1
        M=set(x for x in s.get_model() if x>0)
        # find cycles in shadows
        bad=False
        for pi in range(3):
            adj={}
            for k,v in F.items():
                if k[0]==pi and v in M:
                    adj.setdefault(k[1],[]).append((k[2],v));adj.setdefault(k[2],[]).append((k[1],v))
            # find all fundamental cycles -> block
            seen={}
            for r in adj:
                if r in seen: continue
                seen[r]=(None,None);st=[r];order=[r]
                while st:
                    a=st.pop()
                    for b,v in adj[a]:
                        if seen[a][1]==v: continue
                        if b in seen:
                            # cycle a..b
                            def up(n):
                                P=[n];V=[]
                                while seen[n][0] is not None: V.append(seen[n][1]);n=seen[n][0];P.append(n)
                                return P,V
                            Pa,Va=up(a);Pb,Vb=up(b)
                            sa=set(Va);sb=set(Vb)
                            cyc=(sa^sb)|{v}
                            s.add_clause([-x for x in cyc]);bad=True
                        else: seen[b]=(a,v);st.append(b)
        if not bad:
            sol={k:[(p,q) for (p,q) in E if col[p,q,k] in M] for k in range(paths)}
            u=[p for p in nodes if U[p] in M][0];w=[p for p in nodes if W[p] in M][0]
            sh_={pi:[(k[1],k[2]) for k,v in F.items() if k[0]==pi and v in M] for pi in range(3)}
            return (u,w,sol,sh_),it
if __name__=='__main__':
    dims=tuple(map(int,sys.argv[1:4]));paths=int(sys.argv[4]);lim=float(sys.argv[5])
    t=time.time();r,it=solve(dims,paths,lim)
    print(dims,paths,'iterations',it,'time %.1f'%(time.time()-t))
    if r and r!='timeout':
        u,w,sol,sh=r;print('u',u,'w',w)
        for k in sol:
            # order the path
            adj={}
            for p,q in sol[k]: adj.setdefault(p,[]).append(q);adj.setdefault(q,[]).append(p)
            path=[u];prev=None
            while path[-1]!=w:
                n=[q for q in adj[path[-1]] if q!=prev];prev=path[-1];path.append(n[0])
            print(k,len(path)-1,path)
        names=('xy','xz','yz')
        for pi in range(3):
            a,b=[(0,1),(0,2),(1,2)][pi];A,B=dims[a],dims[b];S={frozenset(e) for e in sh[pi]}
            print(names[pi])
            for i in range(A):
                print('-'.join('o' for _ in range(1))+''.join(('-' if frozenset(((i,j),(i,j+1))) in S else ' ')+'o' for j in range(B-1)))
                if i<A-1: print(' '.join('|' if frozenset(((i,j),(i+1,j))) in S else ' ' for j in range(B)))
    else: print(r)
