import sys,itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc,ITotalizer
from pysat.formula import IDPool
# periodic chain at a cube edge. cells (u,y,w), u,w depth>=0 ; label l in [-K..K] or 'B'
def solve(a,c,K,T,maxcells=None,verbose=0,budget=2000):
    pool=IDPool(); S=Cadical153()
    labs=list(range(-K,K+1))+['B']
    def X(u,r,w,l): return pool.id(('x',u,r,w,l))
    TRUE=pool.id('T'); S.add_clause([TRUE])
    for u in range(a):
        for r in range(c):
            for w in range(a):
                S.add_clause([X(u,r,w,l) for l in labs])
                for l,m in itertools.combinations(labs,2): S.add_clause([-X(u,r,w,l),-X(u,r,w,m)])
    def lit(u,y,w,l): # literal label(u,y,w)==l
        if u<0 or w<0: return -TRUE
        if u>=a or w>=a: return TRUE if l=='B' else -TRUE
        k,r=divmod(y,c)
        if k%2: u,w=w,u
        if l=='B': return X(u,r,w,'B')
        m=l-k
        return X(u,r,w,m) if -K<=m<=K else -TRUE
    def rest(u,y,w,j): # literal : label>=j or B
        if u<0 or w<0: return -TRUE
        if u>=a or w>=a: return TRUE
        v=pool.id(('r',u,y,w,j))
        if ('rd',u,y,w,j) not in done:
            done.add(('rd',u,y,w,j))
            k=y//c
            ls=[lit(u,y,w,l) for l in range(j,k+K+1)]+[lit(u,y,w,'B')]
            S.add_clause([-v]+ls)
            for x in ls: S.add_clause([-x,v])
        return v
    done=set()
    Y=range(-c*K-1,c*(K+1)+1)
    cells=[(u,y,w) for u in range(a) for y in Y for w in range(a)]
    P=lambda q: lit(*q,0)
    for (u,y,w) in cells:
        p=P((u,y,w))
        if p==-TRUE: continue
        if w>T: S.add_clause([-p])
        for w2 in range(w): S.add_clause([-p,-rest(u,y,w2,1)])
    S.add_clause([P((u,y,T)) for u in range(a) for y in Y])
    def some(pairs):
        cl=[]
        for p,q in pairs:
            if p==-TRUE or q==-TRUE: continue
            v=pool.id(('a',p,q)); S.add_clause([-v,p]);S.add_clause([-v,q]); cl.append(v)
        S.add_clause(cl)
    for t in range(T+1):
        low=[(u,y,w) for (u,y,w) in cells if w>=t]
        for du,dy in((1,0),(-1,0),(0,1),(0,-1)):
            some([(P((u,y,w)),rest(u+du,y+dy,w-t,1)) for u,y,w in low])
        some([(P((u,y,w)),lit(u+1,y,w-t,1)) for u,y,w in low])
        some([(P((u,y,w)),rest(u-1,y,w-t,2)) for u,y,w in low])
    some([(P((u,y,w)),rest(u,y,w+1,1)) for u,y,w in cells])
    if maxcells:
        ls=[P(q) for q in cells if P(q)!=-TRUE]
        enc=CardEnc.atmost(ls,maxcells,vpool=pool,encoding=1)
        for cl in enc.clauses:S.add_clause(cl)
    it=0
    while S.solve():
        it+=1
        if it>budget: return 'budget'
        M=set(x for x in S.get_model() if x>0)
        val=lambda l:(l in M) if l>0 else (-l not in M)
        part=[q for q in cells if val(P(q))]
        def comp(st,ins):
            seen={st};stk=[st]
            while stk:
                q=stk.pop()
                for i in range(3):
                    for e in(1,-1):
                        n=list(q);n[i]+=e;n=tuple(n)
                        if n not in seen and ins(n): seen.add(n);stk.append(n)
            return seen
        ps=set(part); cs=comp(part[0],lambda n:n in ps)
        bad=False
        if len(cs)<len(ps):
            bad=True
            rem=set(ps)
            while rem:
                st=next(iter(rem)); cc=comp(st,lambda n:n in ps); rem-=cc
                bd={tuple(q[i]+(e if i==j else 0) for i in range(3)) for q in cc for j in range(3) for e in(1,-1)}-cc
                o=next(iter(ps-cc))
                # some cell of cc and o in P0 -> boundary
                S.add_clause([-P(o),-P(st)]+[P(b) for b in bd if P(b)!=-TRUE])
        # B connected to outside
        isB=lambda q: val(lit(*q,'B'))
        for u in range(a):
            for r in range(c):
                for w in range(a):
                    if isB((u,r,w)):
                        # bfs within region
                        seen={(u,r,w)};stk=[(u,r,w)];ok=False
                        while stk and not ok:
                            q=stk.pop()
                            for i in range(3):
                                for e in(1,-1):
                                    n=list(q);n[i]+=e;n=tuple(n)
                                    if n in seen or n[0]<0 or n[2]<0: continue
                                    if n[0]>=a or n[2]>=a: ok=True;break
                                    if isB(n): seen.add(n);stk.append(n)
                                if ok:break
                            if len(seen)>400: break
                        if not ok and len(seen)<=400:
                            bad=True
                            bd=set()
                            for q in seen:
                                for i in range(3):
                                    for e in(1,-1):
                                        n=list(q);n[i]+=e;n=tuple(n)
                                        if n not in seen and n[0]>=0 and n[2]>=0: bd.add(n)
                            S.add_clause([-lit(u,r,w,'B')]+[lit(*b,'B') for b in bd])
        if not bad:
            L={}
            for u in range(a):
                for r in range(c):
                    for w in range(a):
                        L[u,r,w]=next(l for l in labs if X(u,r,w,l) in M)
            return L,part,it
    return None
if __name__=='__main__':
    a,c,K,T=map(int,sys.argv[1:5]); mc=int(sys.argv[5]) if len(sys.argv)>5 else None
    r=solve(a,c,K,T,mc)
    if not r or r=='budget': print(r)
    else:
        L,part,it=r; print('found',it,'cells',len(part)); print(L);print(part)
