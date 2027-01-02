# independent recomputation of the finite tables in ray_hardware, four_bodies, fewer_selectors
from fractions import Fraction as F
from itertools import combinations, permutations, product
import sys
def faces(facets):
    S=set()
    for f in facets:
        for k in range(1,len(f)+1):
            S|=set(combinations(sorted(f),k))
    return [sorted(s for s in S if len(s)==k) for k in (1,2,3)]
def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def quad(groups):
    u={}
    for i,g in enumerate(groups):
        for j,f in enumerate(g,1):
            z=(i+F(j,len(g)+1))/3
            p=((1-z)**2,2*z*(1-z),z*z)
            assert max(p)==p[i]
            u[f]=tuple(x/p[i] for x in p)
    return u
def recur(groups,extra=False):
    x=71;u={};w={}
    def nxt():
        nonlocal x
        x=(x*x+17)%1000003
        return x
    for i,g in enumerate(groups):
        for f in g:
            r=[F(nxt(),1000003) for _ in range(3)]; r[i]=F(1); u[f]=tuple(r)
    return u
def records(groups,u,i,j):
    """list of (v,w,a,b,s,r,m): s u_v-(1-s)u_w = x u_a - y u_b"""
    out=[]
    for v in groups[i]:
        for w in groups[j]:
            if set(v)<set(w): continue
            for a in groups[i]:
                if a==v: continue
                for b in groups[j]:
                    if b==w or not set(a)<set(b): continue
                    # null vector of columns v,w,a,b by minors
                    V,W,A,B=u[v],u[w],u[a],u[b]
                    c=(det(W,A,B),-det(V,A,B),det(V,W,B),-det(V,W,A))
                    assert all(c)
                    # c0 V + c1 W + c2 A + c3 B=0 ; want c0>0,c1<0,c2<0,c3>0 after scaling
                    if c[0]<0: c=tuple(-t for t in c)
                    if c[1]<0 and c[2]<0 and c[3]>0:
                        n=c[0]-c[1]
                        s=c[0]/n; X=-c[2]/n; Y=c[3]/n
                        out.append((v,w,a,b,s,X/(X+Y),X+Y))
    return out
EX={'012':[(0,1,2)],'012,023':[(0,1,2),(0,2,3)],'012,345':[(0,1,2),(3,4,5)],'circle':[(0,1),(1,2),(0,2)],'sphere':list(combinations(range(4),3))}
def classify(groups,u):
    R={(i,j):{} for i,j in((0,1),(0,2),(1,2))}
    for (i,j) in R:
        for v,w,a,b,s,r,m in records(groups,u,i,j):
            d=R[i,j].setdefault((v,w),{})
            cap=min(F(1),1/m); d[s]=max(d.get(s,0),cap)
    spurs=0; iso=set()
    # one bad pair
    for (i,j),tab in R.items():
        k=3-i-j
        for (v,w),d in tab.items():
            nb=[c for c in groups[k] if all(set(p)<set(q) or set(q)<set(p) for p,q in((c,v),(c,w)))]
            assert len(nb)<=1
            for s,cap in d.items():
                if nb: spurs+=1
                elif cap==1:
                    t=[F(0)]*3; t[i]=s;t[j]=1-s
                    iso.add((tuple(t),(v,w)))
    # at least two bad pairs: brute over label triples
    for L in product(*groups):
        bad=[(i,j) for i,j in R if not set(L[i])<set(L[j])]
        if len(bad)<2: continue
        for e,f in combinations(bad,2):
            for s1,c1 in R[e].get((L[e[0]],L[e[1]]),{}).items():
                for s2,c2 in R[f].get((L[f[0]],L[f[1]]),{}).items():
                    # ratios
                    sh=(set(e)&set(f)).pop(); t=[None]*3; t[sh]=F(1)
                    for (p,q),s in((e,s1),(f,s2)):
                        if p==sh: t[q]=(1-s)/s
                        else: t[p]=s/(1-s)
                    S=sum(t); t=[x/S for x in t]
                    ok=True
                    for (p,q) in bad:
                        b=t[p]+t[q]; cap=R[p,q].get((L[p],L[q]),{}).get(t[p]/b)
                        if cap is None or b>cap: ok=False
                    if ok: iso.add((tuple(t),L))
    return spurs,len(iso)
def five(groups,u):
    rec=records(groups,u,0,2)
    return len({(v,w,s) for v,w,a,b,s,r,m in rec if m<=1}), len(rec), min((m for *_,m in rec),default=None), {x[4] for x in rec}&{x[5] for x in rec}
if __name__=='__main__':
    for n,fs in EX.items():
        g=faces(fs);u=quad(g)
        print(n,'spurs,iso',classify(g,u),'five',five(g,u))
    for n in('012,023','012,345','sphere'):
        g=faces(EX[n]);h={}
        for p in permutations(g[0]):
            for q in permutations(g[2]):
                gg=[list(p),g[1],list(q)];u=quad(gg)
                k=five(gg,u)[0]; h[k]=h.get(k,0)+1
        print('orders',n,sum(h.values()),sorted(h.items()))
    for n in('012,023','012,345','sphere'):
        g=faces(EX[n])
        for name,u in(('quad',quad(g)),('recur',recur(g))):
            RR={}
            for p in((0,1),(0,2),(1,2)):
                r=records(g,u,*p);A={x[4] for x in r};Rv={x[5] for x in r}
                RR[p]=(A,Rv); print(n,name,p,len(r),'shared fractions',len(A&Rv))
            # interior crossings and concurrency
            rat={p:{z/(1-z) for z in RR[p][0]|RR[p][1]} for p in RR}
            pts=set()
            conc=sum((x*y in rat[0,2]) for x in rat[0,1] for y in rat[1,2])
            tot=len(rat[0,1])*len(rat[0,2])+len(rat[0,1])*len(rat[1,2])+len(rat[0,2])*len(rat[1,2])
            print('   crossings',tot,'concurrent',conc)
