"""reduce studs greedily; is_lock test independent python"""
import sys,ast,random
from itertools import combinations,product
def is_lock(k,hid,col,off=None):
    off=off or [2]*k; m=k+len(hid); size=[o+1 for o in off]+list(hid); C={}
    for b,a,c,e in col: C.setdefault((b,a),set()).add((c,e)); C.setdefault((c,e),set()).add((b,a))
    poses=[()]
    for b in range(m):
        poses=[p+(a,) for p in poses for a in range(size[b]) if not any((c,p[c]) in C.get((b,a),()) for c in range(b))]
    dem={p:sum(1<<i for i in range(k) if p[i]==off[i]) for p in poses}
    if 0 in dem.values(): return False
    for Y in sorted(range(1,1<<k),key=lambda y:bin(y).count('1')):
        S={p for p in poses if dem[p]&~Y==0}
        if not S: return False
        st=[S.pop()]
        while st:
            p=st.pop()
            for b in range(m):
                for d in (-1,1):
                    q=p[:b]+(p[b]+d,)+p[b+1:]
                    if q in S: S.discard(q); st.append(q)
        if S: return False
    return True
def reduce(k,hid,col,rnd,orb=None):
    col=list(col); ch=True
    while ch:
        ch=False; rnd.shuffle(col)
        for c in col[:]:
            t=[x for x in col if x!=c and (orb is None or x!=orb(c))]
            if is_lock(k,hid,t): col=t; ch=True; break
    return sorted(col)
if __name__=="__main__":
    import io,contextlib
    from symm import auto; from vis4 import run
    k=int(sys.argv[1]);fixed=int(sys.argv[2]);hid=list(map(int,sys.argv[3].split(',')));mode=int(sys.argv[4]);N=int(sys.argv[5])
    best={}
    for seed in range(N):
        with contextlib.redirect_stdout(io.StringIO()):
            def pre(S,X,nv,s=seed):
                if mode<9: auto(k,fixed,hid,mode)(S,X,nv)
                r=random.Random(s); vs=sorted(set(X.values())); S.set_phases([v if r.random()<.25 else -v for v in vs])
            col=run(k,len(hid),images=10,seed=seed,hid=hid,pre=pre,sym=0,quiet=1,maxtime=100)
        if not col: print("none");continue
        r=reduce(k,hid,col,random.Random(seed))
        key=tuple(r)
        if key not in best: best[key]=1; print(len(r)," ".join(f"{b}{a}-{c if c<k else 'h'+'gijk'[c-k]}{e}" for b,a,c,e in r),flush=True)
