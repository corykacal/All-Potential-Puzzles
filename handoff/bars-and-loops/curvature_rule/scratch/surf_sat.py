# search for rules whose cubical complex is a closed NPC surface with given sum(deg-4)
import sys, itertools, time
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
def build(n, total, d0, mode='eq'):
    N=1<<n
    r=[v+1 for v in range(N)]
    top=N
    cl=[]
    def new():
        nonlocal top
        top+=1; return top
    # square var
    sq={}
    for v in range(N):
        for i in range(n):
            if v>>i&1: continue
            for j in range(i+1,n):
                if v>>j&1: continue
                s=new(); sq[(v,i,j)]=s
                a=[r[v],r[v^(1<<i)],r[v^(1<<j)],r[v^(1<<i)^(1<<j)]]
                for x in a: cl.append([-s,x])
                cl.append([s]+[-x for x in a])
    def S(v,i,j):
        if i>j: i,j=j,i
        return sq[(v&~(1<<i)&~(1<<j),i,j)]
    for v in range(N):
        for i in range(n):
            w=v^(1<<i)
            oth=[j for j in range(n) if j!=i]
            # if edge v,w present: exactly two j with S(v,i,j)
            E=[-r[v],-r[w]]
            if v<w:
                for T in itertools.combinations(oth,3):
                    cl.append(E+[-S(v,i,j) for j in T])
                for T in itertools.combinations(oth,len(oth)-1):
                    cl.append(E+[S(v,i,j) for j in T])
        # at least one neighbour
        for T in itertools.combinations(range(n),n-3):
            cl.append([-r[v]]+[r[v^(1<<i)] for i in T])
        for i,j,k in itertools.combinations(range(n),3):
            cl.append([-S(v,i,j),-S(v,i,k),-S(v,j,k)])
    D=[]
    for v in range(N):
        for k in range(5,n+1):
            d=new(); D.append(d)
            # d <-> r_v & deg>=k
            cl.append([-d,r[v]])
            for T in itertools.combinations(range(n),k):
                cl.append([-r[v]]+[-r[v^(1<<i)] for i in T]+[d])
            for T in itertools.combinations(range(n),n-k+1):
                cl.append([-d]+[r[v^(1<<i)] for i in T])
    if total is not None:
        enc=CardEnc.equals(lits=D,bound=total,top_id=top,encoding=EncType.seqcounter) if mode=='eq' else CardEnc.atmost(lits=D,bound=total,top_id=top,encoding=EncType.seqcounter)
        cl+=enc.clauses; top=max(top,enc.nv)
    # symmetry: vertex 0 present with link cycle 0..d0-1
    cl.append([r[0]])
    for i in range(n):
        cl.append([r[1<<i]] if i<d0 else [-r[1<<i]])
    for i in range(d0):
        for j in range(i+1,d0):
            adj=(j==i+1) or (i==0 and j==d0-1)
            cl.append([r[(1<<i)|(1<<j)]] if adj else [-r[(1<<i)|(1<<j)]])
    return N,cl
def analyse(n,R):
    R=set(R)
    V=len(R)
    E=sum(1 for v in R for i in range(n) if not v>>i&1 and v^(1<<i) in R)
    F=sum(1 for v in R for i in range(n) for j in range(i+1,n) if not v>>i&1 and not v>>j&1 and v^(1<<i) in R and v^(1<<j) in R and v^(1<<i)^(1<<j) in R)
    seen=set();comps=0
    for v in R:
        if v in seen: continue
        comps+=1;st=[v];seen.add(v)
        while st:
            a=st.pop()
            for i in range(n):
                b=a^(1<<i)
                if b in R and b not in seen: seen.add(b);st.append(b)
    return V,E,F,V-E+F,comps
if __name__=='__main__':
    n=int(sys.argv[1]); total=None if sys.argv[2]=='any' else int(sys.argv[2]); d0=int(sys.argv[3]); lim=int(sys.argv[4]) if len(sys.argv)>4 else 1
    t=time.time()
    N,cl=build(n,total,d0)
    with Cadical153(bootstrap_with=cl) as s:
        c=0
        while c<lim and s.solve():
            m=s.get_model()
            R=[v for v in range(N) if m[v]>0]
            print(analyse(n,R),R,round(time.time()-t,2),flush=True)
            s.add_clause([-m[v] for v in range(N)])
            c+=1
        print('done',c,round(time.time()-t,2))
