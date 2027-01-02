"""Incremental search: one solver for all digraphs on n pads, arcs are assumptions.
Prints one certificate per line for the cell checker. Graphs without a straight layout go to the in-plane search."""
import sys, itertools, time
from pysat.solvers import Cadical153, Glucose4
import t1f
class Straight:
    def __init__(s,n):
        s.n=n; c=[0]
        def nv(): c[0]+=1; return c[0]
        S=s.S=Glucose4(incr=False); add=S.add_clause; R=range(n)
        s.x={(i,j):nv() for i in R for j in R if i!=j}
        s.A=[[nv() for w in range(3)] for v in R]; s.sg=[nv() for v in R]; s.lt={}
        for w in range(3):
            for i in R:
                for j in range(i+1,n): q=nv(); s.lt[w,i,j]=q; s.lt[w,j,i]=-q
            for i,j,k in itertools.permutations(R,3): add([-s.lt[w,i,j],-s.lt[w,j,k],s.lt[w,i,k]])
        s.L={(i,j,w):nv() for i,j in s.x for w in range(3)}
        for v in R:
            add(s.A[v])
            for a,b in itertools.combinations(s.A[v],2): add([-a,-b])
        for (i,j),x in s.x.items():
            add([-x]+[s.L[i,j,w] for w in range(3)])
            for w in range(3):
                l=s.L[i,j,w]; add([-l,x]); add([-l,-s.A[i][w]]); add([-l,-s.A[j][w]])
                add([-x,-s.A[j][w],-s.sg[j],s.lt[w,i,j]]); add([-x,-s.A[j][w],s.sg[j],s.lt[w,j,i]])
        for i in R:
            for j,k in itertools.combinations([v for v in R if v!=i],2):
                for w in range(3):
                    a,b=s.L[i,j,w],s.L[i,k,w]
                    add([-a,-b,s.lt[w,j,i],s.lt[w,k,i]]); add([-a,-b,s.lt[w,i,j],s.lt[w,i,k]])
    def solve(s,arcs):
        if not s.S.solve(assumptions=[s.x[e] for e in arcs]): return None
        m=s.S.get_model(); val=lambda q:(m[abs(q)-1]>0)==(q>0); R=range(s.n)
        a=[next(w for w in range(3) if val(s.A[v][w])) for v in R]
        rk=[[sum(val(s.lt[w,j,i]) for j in R if j!=i) for i in R] for w in range(3)]
        return a,[1 if val(s.sg[v]) else -1 for v in R],rk,{(i,j):('G',u,3-u-a[j],a[j]) for i,j in arcs for u in [next(w for w in range(3) if val(s.L[i,j,w]))]}
def line(n,rows,cert):
    a,s,rk,R=cert; o=[n]+list(rows)+a+s+rk[0]+rk[1]+rk[2]
    for i in range(n):
        for j in range(n):
            if rows[i]>>j&1:
                r=R[i,j]; o+= [0,r[1],r[2],0] if r[0]=='G' else [1,r[1],r[2],r[3]]
    return ' '.join(map(str,o))
if __name__=="__main__":
    n=int(sys.argv[1]); p,q=(int(sys.argv[2]),int(sys.argv[3])) if len(sys.argv)>3 else (0,1)
    from cells import good,table
    S=Straight(n); t=time.time(); tot=0; hard=[]; 
    for c,l in enumerate(sys.stdin):
        if c%q!=p: continue
        rows=tuple(map(int,l.split())); tot+=1
        arcs=[(i,j) for i in range(n) for j in range(n) if rows[i]>>j&1]
        r=S.solve(arcs); k=0
        while r is None or (k and not (table(n,arcs,r) and good(n,arcs,r)[0])):
            k+=1
            if k>14: break
            r=t1f.solve(n,arcs,maxfree=k)
        if k: hard.append((k,rows))
        print(line(n,rows,r) if k<=14 else f'{n} FAIL {rows}')
    print('n',n,'graphs',tot,'not straight',len(hard),'seconds',round(time.time()-t,1),file=sys.stderr)
    for h in hard[:60]: print('  ',h,file=sys.stderr)
