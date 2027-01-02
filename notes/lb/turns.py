# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# Turn graph of the whole box, by cubes: pushes of any group, then the pawl follows its weight.
import itertools
from chamber import box, sh
def run(N,F,l,b):
    old,room,plates,rods,pawl,lifter=box(N,F,l,b); new=old|room
    parts=plates+rods+[pawl,lifter]; A=len(parts)-2
    opts=[[(0,0,0),(0,1,0)] for _ in plates]+[[(p,0,q) for p in(0,1) for q in(0,1)] for _ in rods]+[[(0,0,0),(0,0,1)]]*2
    def ok(a,k=None):
        sets=[sh(p,d) for p,d in zip(parts,a)][:k]
        return all(s<=new for s in sets) and sum(map(len,sets))==len(set().union(*sets))
    okold={a[:-2] for a in itertools.product(*opts) if a[-1]==a[-2]==(0,0,0) and ok(a,A)}
    full={a for a in itertools.product(*opts) if ok(a)}
    def dirs(a,c):
        ds={tuple(y-x for x,y in zip(p,q)) for p,q in zip(a,c)}-{(0,0,0)}
        return len(ds)==1 and sum(abs(v) for v in next(iter(ds)))==1
    for a in full: assert a[:-2] in okold
    for g in(-1,1):
        def sink(a): return a[:A]+((a[A][0],a[A][1],a[A][2]+g),)+a[A+1:]
        def rest(a): return a in full and sink(a) not in full
        def fall(a):
            while sink(a) in full: a=sink(a)
            return a
        R=[a for a in full if rest(a)]
        T={a:{fall(c) for c in full if dirs(a,c) and any(a[i]!=c[i] for i in range(A+2) if i!=A)} for a in R}
        assert all(t in T for s in T.values() for t in s)
        if g==1: assert all(a in T[c] for a in R for c in T[a]), 'upside down turns can be undone'
        L=lambda a:a[l][1]; B=lambda a:a[b][1]
        seen=set()
        for a in R:
            for c in T[a]:
                u,v=a[:A],c[:A]
                if u!=v:
                    assert dirs(u,v)
                    if g==-1: assert not(L(a)==1 and L(c)==0) or (B(a)==1 and B(c)==1)
                    seen.add((u,v))
        want={(u,v) for u in okold for v in okold if dirs(u,v) and (g==1 or not(u[l][1]==1 and v[l][1]==0) or (u[b][1]==1 and v[b][1]==1))}
        assert seen==want,(len(seen),len(want))
        # all rest arrangements over one old arrangement are joined by turns that keep it
        for a in R:
            for c in R:
                if a[:A]==c[:A] and a!=c: assert c in T[a]
    return len(full),len(okold)
if __name__=='__main__':
    for N in(2,3):
        for l,b in itertools.permutations(range(N),2):
            for F in [[],[[(0,True),(1,False),(N-1,True)]]]:
                print(N,l,b,len(F),run(N,F,l,b))
