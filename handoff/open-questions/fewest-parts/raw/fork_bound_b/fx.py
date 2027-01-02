import sys,time
sys.path.insert(0,'raw/fork_bound')
from core import *
def fixedQ(n,P,perm,extra=None):
    """exists linear ext L of P with Q∩L coherent, Q= i<j & perm"""
    S=Cadical153(); cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    L={}
    for i in range(n):
        for j in range(i): v=nv(); L[j,i]=v; L[i,j]=-v
    for i in range(n):
        for j in range(n):
            if P[i][j]: S.add_clause([L[i,j]])
            for k in range(n):
                if len({i,j,k})==3: S.add_clause([-L[i,j],-L[j,k],L[i,k]])
    Q=[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)]
    M=minima(n,P); below=[[m for m in M if m==y or P[m][y]] for y in range(n)]
    c={}
    for x in range(n):
        for y in range(n):
            if Q[x][y] and not P[x][y]:
                cs=[]
                for m in below[y]: c[x,y,m]=nv(); cs.append(c[x,y,m])
                S.add_clause([-L[x,y]]+cs)
                for a in range(len(cs)):
                    for b in range(a): S.add_clause([-cs[a],-cs[b]])
    for x in range(n):
        for y in range(n):
            if not(Q[x][y] and not P[x][y]): continue
            for z in range(n):
                if not(Q[x][z] and Q[z][y]): continue
                pre=[-L[x,z],-L[z,y]]
                if P[z][y]:
                    for m in below[y]:
                        S.add_clause(pre+[-c[x,y,m]]+([c[x,z,m]] if m in below[z] else []))
                else:
                    for m in below[y]: S.add_clause(pre+[-c[x,y,m],c[z,y,m]])
    r=S.solve()
    if not r: S.delete(); return None
    mod=set(l for l in S.get_model() if l>0)
    val=lambda i,j:(L[i,j] in mod) if L[i,j]>0 else (-L[i,j] not in mod)
    o=sorted(range(n),key=lambda j:sum(val(i,j) for i in range(n) if i!=j))
    con={(x,y):m for (x,y,m),w in c.items() if w in mod and o.index(x)<o.index(y)}
    S.delete(); return o,con
if __name__=='__main__':
    t=time.time(); st={}
    for l in open(sys.argv[1]):
        h,p,e=l.split(':'); n=int(h.split()[2]); perm=list(map(int,p.split()))
        P=[[False]*n for _ in range(n)]
        for t1 in e.split():
            a,b=map(int,t1.split('-'));P[a][b]=True
        r=fixedQ(n,P,perm); st[bool(r)]=st.get(bool(r),0)+1
        if not r: print('FAIL',l)
    print(st,time.time()-t)
