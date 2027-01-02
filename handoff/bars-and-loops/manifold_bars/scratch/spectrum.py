# all closed surface components of chi<0 in a 5-bar box: lazily block, record chi, orientability, size
from five import *
from pysat.card import CardEnc, EncType
def orientable(comp):
    P=set(comp); N=len(comp[0])
    def sh(p,s): return p[:s[0]]+(p[s[0]]+s[1],)+p[s[0]+1:]
    # squares as (lowest corner,i,j); adjacency over edges; orientation +-1 rel e_i^e_j
    col={}
    sq=[]
    edges={}
    for p in P:
        for i in range(N):
            for j in range(i+1,N):
                a,b=sh(p,(i,1)),sh(p,(j,1))
                if a in P and b in P and sh(a,(j,1)) in P:
                    Q=(p,i,j); sq.append(Q)
                    # boundary of Q: +(p,i) +(a,j) -(b,i) -(p,j)
                    for e,s in (((p,i),1),((a,j),1),((b,i),-1),((p,j),-1)): edges.setdefault(e,[]).append((Q,s))
    adj={q:[] for q in sq}
    for e,l in edges.items():
        (q,s),(r,t)=l
        adj[q].append((r,-s*t)); adj[r].append((q,-s*t))
    col={sq[0]:1}; st=[sq[0]]
    while st:
        q=st.pop()
        for r,w in adj[q]:
            if r in col:
                if col[r]!=col[q]*w: return False
            else: col[r]=col[q]*w; st.append(r)
    return True
def main(sizes,tmax,stopnon=True):
    B,extra=setup(sizes); N=len(sizes); L=B['L']; pts=B['pts']
    s=Solver(name='cadical153',bootstrap_with=B['cl']+extra)
    top=B['cnt'][0]; D=[]
    for p in pts:
        st=[]
        for i in range(N):
            for d in (1,-1):
                q=p[i]+d
                if 0<=q<sizes[i]: st.append(L[p[:i]+(q,)+p[i+1:]])
        if len(st)<5: continue
        top+=1; dv=top; D.append(dv)
        c=CardEnc.atleast(lits=st,bound=5,top_id=top,encoding=EncType.seqcounter)
        top=max(top,c.nv)
        for cl in c.clauses: s.add_clause([-dv]+cl)
        s.add_clause([-dv,L[p]])
    s.add_clause(D)
    for i in range(N): s.add_clause([L[p] for p in pts if p[i]==0])
    stats=collections.Counter(); ex={}; t=time.time(); it=0
    while s.solve():
        it+=1; m=set(x for x in s.get_model() if x>0)
        P=[p for p in pts if L[p] in m]
        for c in components(P):
            lk=links(c,sizes)
            pinch=[p for p in c if len(lk[p][0])!=1]
            deg5=any(len(x)>=5 for p in c for x in lk[p][0])
            if pinch: key=('pinched',)
            else: 
                e=euler(c); key=(e,orientable(c))
            stats[key]+=1
            if key not in ex or len(ex[key])>len(c):
                ex[key]=c
                if key!=('pinched',) and not key[1]: print('NONORIENTABLE',sizes,key,len(c),c,flush=True)
            s.add_clause([-L[p] for p in c])
        if it%200==0: print(it,round(time.time()-t,1),dict(stats),{k:len(v) for k,v in ex.items()},flush=True)
        if time.time()-t>tmax: print('timeout'); break
    else: print('complete')
    print(sizes,it,round(time.time()-t,1),dict(stats),{k:len(v) for k,v in ex.items()})
    return ex
if __name__=='__main__':
    main(eval(sys.argv[1]),float(sys.argv[2]))
