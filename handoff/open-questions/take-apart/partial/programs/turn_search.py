import sys,itertools,math,time
from functools import lru_cache
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
# cells (x,y,z), axis upright through (ax,ay) (multiples of 1/2), cell x covers [x,x+1]
def arcs(x0,y0,r):
    # angle intervals of circle radius r inside open unit square at x0,y0 (relative to axis)
    cuts=[-math.pi,math.pi]
    for X in (x0,x0+1):
        if abs(X)<r:
            t=math.acos(X/r); cuts+= [t,-t]
    for Y in (y0,y0+1):
        if abs(Y)<r:
            t=math.asin(Y/r); cuts+=[t, math.pi-t if t>=0 else -math.pi-t]
    cuts.sort(); out=[]
    for a,b in zip(cuts,cuts[1:]):
        if b-a<1e-9: continue
        m=(a+b)/2; px,py=r*math.cos(m),r*math.sin(m)
        if x0<px<x0+1 and y0<py<y0+1: out.append((a,b))
    return out
def rr(x0,y0):
    f=lambda a:0 if a<0<a+1 else min(abs(a),abs(a+1))
    return math.hypot(f(x0),f(y0)),max(math.hypot(x0+i,y0+j) for i in(0,1) for j in (0,1))
@lru_cache(None)
def meets(cx,cy,dx,dy):
    a,b=rr(cx,cy);c,d=rr(dx,dy);lo,hi=max(a,c),min(b,d)
    if hi-lo<1e-9: return False
    n=60
    for s in range(n):
        r=lo+(hi-lo)*(s+.5)/n
        for (p,q) in arcs(cx,cy,r):
            for (u,v) in arcs(dx,dy,r):
                for k in(-1,0,1):
                    # exists t in [0,pi/2]: (p+t,q+t) meets (u+2kpi,v+2kpi)
                    U,V=u+2*k*math.pi,v+2*k*math.pi
                    if U<q+math.pi/2-1e-9 and p<V-1e-9: return True
    return False
def rot(c,ax,ay):
    x,y,z=c; X,Y=x+.5-ax,y+.5-ay
    return (round(-Y+ax-.5),round(X+ay-.5),z)
def conn(S):
    S=set(S); st=[next(iter(S))]; seen=set(st)
    while st:
        x,y,z=st.pop()
        for d in((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
            n=(x+d[0],y+d[1],z+d[2])
            if n in S and n not in seen: seen.add(n); st.append(n)
    return seen
def solve(m,h,ax,ay,filled,K,out=(0,0,1),T=300,verbose=True,connect=True):
    R=list(itertools.product(range(m),range(m),range(h))); Rs=set(R)
    G={c:i+1 for i,c in enumerate(R)}; C={c:i+1+len(R) for i,c in enumerate(R)}; nv=2*len(R)
    cl=[[-G[c],-C[c]] for c in R]
    for c in R:
        rc=rot(c,ax,ay)
        for d in R:
            if d[2]==c[2] and meets(c[0]-ax,c[1]-ay,d[0]-ax,d[1]-ay): cl.append([-G[c],-C[d]])
        for t in range(0,m+h+3):
            q=tuple(rc[i]+t*out[i] for i in range(3))
            if q in Rs: cl.append([-G[c],-C[q]])
    for d in((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
        big=[]
        for c in R:
            q=tuple(c[i]+d[i] for i in range(3))
            if q in Rs: nv+=1; cl+=[[-nv,G[c]],[-nv,C[q]]]; big.append(nv)
        cl.append(big)
    if filled:
        S={}
        for c in R: nv+=1; S[c]=nv; cl+=[[-nv,G[c],C[c]],[nv,-G[c]],[nv,-C[c]]]
        for ax_ in range(3):
            for c in R:
                for L in range(2,max(m,h)):
                    e=list(c);e[ax_]+=L;e=tuple(e)
                    if e not in Rs: break
                    for j in range(1,L):
                        f=list(c);f[ax_]+=j; cl.append([-S[c],-S[e],S[tuple(f)]])
    card=CardEnc.atmost([v for v in list(G.values())+list(C.values())],K,top_id=nv,encoding=EncType.seqcounter)
    s=Cadical153(bootstrap_with=cl+card.clauses); t0=time.time();it=0
    while True:
        if time.time()-t0>T: return 'time'
        if not s.solve(): return None
        mod=set(v for v in s.get_model() if v>0); it+=1
        g=[c for c in R if G[c] in mod]; k=[c for c in R if C[c] in mod]; bad=False
        for P,V in((g,G),(k,C)):
            if not connect: break
            A=conn(P)
            if len(A)<len(P):
                bad=True
                B=conn([c for c in P if c not in A])
                for comp in (A,B):
                    # some cell a in comp, some b outside => neighbour of comp present
                    nb=set()
                    for c in comp:
                        for d in((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
                            q=tuple(c[i]+d[i] for i in range(3))
                            if q in Rs and q not in comp: nb.add(q)
                    a=next(iter(comp)); b=next(c for c in P if c not in comp)
                    s.add_clause([-V[c] for c in comp]+[-V[b]]+[V[c] for c in nb])
        if not bad: return g,k,it
def show(g,k,m,h):
    for y in reversed(range(m)):
        print('   '.join(''.join('G' if (x,y,z) in g else 'C' if (x,y,z) in k else '.' for x in range(m)) for z in range(h)))
if __name__=='__main__':
    m,h,ax,ay,f,K,T=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]),float(sys.argv[7])
    best=None
    while True:
        t=time.time(); r=solve(m,h,ax,ay,f,K,T=T)
        if r is None or r=='time': print('K',K,'->',r,round(time.time()-t,1),flush=True);break
        g,k,it=r; n=len(g)+len(k); print('found',len(g),'+',len(k),'=',n,'it',it,round(time.time()-t,1),flush=True); best=r; K=n-1
        show(g,k,m,h)
