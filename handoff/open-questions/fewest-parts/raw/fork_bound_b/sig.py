import sys,time
sys.path.insert(0,'raw/fork_bound')
from core import *
def load(f):
    for l in open(f):
        h,p,e=l.split(':'); n=int(h.split()[2]); perm=list(map(int,p.split()))
        P=[[False]*n for _ in range(n)]
        for t1 in e.split():
            a,b=map(int,t1.split('-'));P[a][b]=True
        yield n,perm,P
def sigma(n,P,perm,rev=False,fixed=None):
    """order σ on minima; p(x)=σ-min M(x); R = Q and p(x)>=p(y); permissive condition of ForkBound"""
    M=minima(n,P); below=[[m for m in M if m==y or P[m][y]] for y in range(n)]
    S=Cadical153(); cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    L={}
    for i in M:
        for j in M:
            if j<i: v=nv(); L[j,i]=v; L[i,j]=-v
    for i in M:
        for j in M:
            for k in M:
                if len({i,j,k})==3: S.add_clause([-L[i,j],-L[j,k],L[i,k]])
    Q=[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)]
    if rev:
        for i in M:
            for j in M:
                if Q[i][j]: S.add_clause([L[j,i]])
    f={}  # f[x,m]: m is first of M(x)
    for x in range(n):
        for m in below[x]:
            f[x,m]=nv()
            for k in below[x]:
                if k!=m: S.add_clause([-f[x,m],L[m,k]])
        S.add_clause([f[x,m] for m in below[x]])
    new=[(x,y) for x in range(n) for y in range(n) if Q[x][y] and not P[x][y]]
    lt=lambda a,b: L[a,b] if a!=b else None
    # bad: x<z<y in R, x->y new, m in M(y), not m<=_Q z (auto M(z)), p(z)<m<=p(x), and p(y)<=p(z)
    for x,y in new:
        for z in range(n):
            if Q[x][z] and Q[z][y]:
                for m in below[y]:
                    if m==z or Q[m][z]: continue
                    for a in below[x]:
                        if a!=m and False: pass
                        for b in below[z]:
                            if b==m: continue
                            if a==b: continue
                            for c in below[y]:
                                # p(x)=a,p(z)=b,p(y)=c ; c<=b<m<=a
                                cl=[-f[x,a],-f[z,b],-f[y,c],-L[b,m]]
                                if a!=m: cl.append(-L[m,a])
                                if c!=b: cl.append(-L[c,b])
                                S.add_clause(cl)
    r=S.solve()
    if not r: S.delete(); return None
    mod=set(l for l in S.get_model() if l>0)
    val=lambda i,j:(L[i,j] in mod) if L[i,j]>0 else (-L[i,j] not in mod)
    o=sorted(M,key=lambda j:sum(val(i,j) for i in M if i!=j)); S.delete()
    return o
if __name__=='__main__':
    st={}
    for n,perm,P in load(sys.argv[1]):
        k=(bool(sigma(n,P,perm)),bool(sigma(n,P,perm,True)))
        st[k]=st.get(k,0)+1
    print(st)
