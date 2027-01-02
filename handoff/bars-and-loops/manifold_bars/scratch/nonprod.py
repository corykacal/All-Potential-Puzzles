# is there a closed surface component in 4 bars that is not a product of planar rings?  Block components lazily.
from enum4 import *
def run(sizes,u,link,tmax=120,maxit=100000):
    B=build(sizes); N=len(sizes); s=Solver(name='cadical153',bootstrap_with=B['cl']); L=B['L']
    for p in B['pts']:
        for i,j,k in combinations(range(N),3):
            a,b,c=B['S'].get((p,i,j)),B['S'].get((p,i,k)),B['S'].get((p,j,k))
            if a and b and c and p[i]+1<sizes[i] and p[j]+1<sizes[j] and p[k]+1<sizes[k]:
                s.add_clause([-a,-b,-c])
    s.add_clause([L[u]])
    k=len(link)
    for a in range(k):
        i,d=link[a]; j,dd=link[(a+1)%k]; v=B['sq'](u,i,d,j,dd)
        if v is None: return 'out'
        s.add_clause([v])
    t=time.time(); it=0; seen=set()
    while s.solve():
        it+=1
        m=set(x for x in s.get_model() if x>0)
        P=[p for p in B['pts'] if L[p] in m]
        for c in components(P):
            if u in c:
                lk=links(c,sizes)
                if any(len(lk[p][0])!=1 for p in c): print('pinched',len(c)); 
                pt=product_type(c)
                if pt is None: return ('NONPRODUCT',len(c),euler(c),c)
                seen.add((len(c),pt))
                s.add_clause([-L[p] for p in c])
        if time.time()-t>tmax or it>maxit: return ('timeout',it,len(seen))
    return ('none',it,sorted(seen)[:6],round(time.time()-t,1))
if __name__=='__main__':
    n=int(sys.argv[1]); link=[(0,1),(1,1),(3,1),(2,1)]  # bar0 opposite bar3, bar1 opposite bar2, extreme corner
    sizes=[n]*4
    for u in product(range(n-1),repeat=4):
        if u[1]>u[2]: continue
        r=run(sizes,u,link,tmax=30)
        print(u,r if r[0]!='NONPRODUCT' else (r[0],r[1],r[2]))
        if r[0]=='NONPRODUCT': print(r[3]); break
