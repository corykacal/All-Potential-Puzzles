import sys;from core import *
def machine(n,arcs,k1,k2,rails):
    """rulers u,v cut in k1,k2 pieces + latch. returns sizes, ok, decode"""
    A=set(arcs)|{(i,i) for i in range(n)}
    tu=[(c,i) for i in range(n) for c in 'rkg'][:-1] if not rails else [(c,i) for i in range(n) for c in 'akg'][:-1]
    tv=[(c,i) for i in range(n) for c in 'rkg'][:-1] if not rails else [(c,i) for i in range(n) for c in 'sckg'][:-1]
    def cut(T,k):
        q,r=divmod(len(T),k);o=[];a=0
        for j in range(k):
            L=q+(j<r); o.append(([] if j==0 else ['W'])+T[a:a+L]+([] if j==k-1 else ['D']));a+=L
        return o
    U=cut(tu,k1);V=cut(tv,k2);bars=U+V+[[0,1,2]]
    def same(B,p,x,q,y):
        a,b=B[p][x],B[q][y]
        d=a=='D';w=b=='W'
        if q>p+1: return d or w
        if d: return not w
        if w: return True
        return x==len(B[p])-1-(1 if B[p][-1]=='D' else 0) and y==1
    def uv(a,b):
        if a in('W','D') or b in ('W','D'): return True
        if not rails: return not(a[0]=='k'==b[0]) or (a[1],b[1]) in A
        if a[0]=='a' or b[0]=='s': return True
        return a[0]=='k'==b[0] and (a[1],b[1]) in A
    def lat(side,a,z):
        if a in('W','D'): return True
        if z==1: return a[0]=='k'
        return not(a[0]=='g' and z==(0 if side==0 else 2))
    def ok(a,x,b,y):
        if b==k1+k2: return lat(0 if a<k1 else 1,bars[a][x],y)
        if b<k1: return same(U,a,x,b,y)
        if a>=k1: return same(V,a-k1,x,b-k1,y)
        return uv(bars[a][x],bars[b][y])
    def read(p):
        us=[bars[i][p[i]] for i in range(k1)];vs=[bars[i+k1][p[i+k1]] for i in range(k2)]
        us=[x for x in us if x not in('W','D')];vs=[x for x in vs if x not in('W','D')]
        assert us and vs and len(us)<3 and len(vs)<3
        z=p[-1]
        if z==0: return us[0][1]
        if z==2: return vs[0][1]
        return us[0][1] if us[0][1]==vs[0][1] else None
    return [len(b) for b in bars],ok,read
def check(n,arcs,N,rails):
    k1,k2=N//2,(N-1)//2
    s,ok,read=machine(n,arcs,k1,k2,rails);l=max(s)
    c=26 if rails else 24
    assert len(s)==N and N*l<=c*n,(n,N,l)
    if not rails and N<=2*n+2: assert N*l<=12*n+8
    P=poses(s,ok)
    prob,st,cor=quotient(P,read)
    assert not prob,prob[:3]
    assert sorted(st)==list(range(n))
    assert sorted(t for t,_ in cor)==sorted(tuple(sorted(a)) for a in arcs)
    want=graph_b(n,arcs)
    return len(P),P,st,cor,want
import random
tot=0
for rails in (0,1):
  for n in (1,2,3,4):
    gs=list(graphs(n))
    for N in range(3,6*n):
        sel=gs if (n<4 or N in(3,4,5,6*n-1)) else random.Random(N).sample(gs,4)
        if n==4 and N==6*n-1: sel=random.Random(1).sample(gs,8)+[gs[-1],gs[0]]
        for g in sel:
            g=[e if random.random()<.5 else e[::-1] for e in g]
            k,P,st,cor,w=check(n,g,N,rails)
            C=cubes(P)
            if n<=3 or N==3:
                b=betti(P)+[0]; assert (b[0],b[1])==w and not any(b[2:]),(b,w)
                for c in list(st.values())+[c for _,c in cor]:
                    assert betti(c)==[1]
            else:
                chi=sum((-1)**i*len(x) for i,x in enumerate(C)); assert chi==w[0]-w[1]
                for c in list(st.values()): assert sum((-1)**i*len(x) for i,x in enumerate(cubes(c)))==1
            if rails: assert len(C)<=2
            tot+=1
    print('rails' if rails else 'relay','n',n,'N 3..',6*n-1,'ok',tot,flush=True)
for n in range(5,400):
  for N in range(3,6*n):
    b=(N-1)//2;a=N//2
    f=lambda L,k: -(-L//k)+(0 if k==1 else 1 if k==2 else 2)
    l=max(3,f(3*n-1,a),f(3*n-1,b)); assert N*l<=24*n and (N>2*n+2 or N*l<=12*n+8)
    l=max(3,f(3*n-1,a),f(4*n-1,b)); assert N*l<=26*n
print('constants ok to n=399')
