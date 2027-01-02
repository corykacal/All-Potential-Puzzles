"""Squaring slots: block bill by tangent linear programs (lower) and the stated samples (upper); pattern counts; allocation."""
import numpy as np, itertools, math
from fractions import Fraction as F
from scipy.optimize import linprog
from collections import Counter
def lp(word,K=400):
    n=len(word);nv=2*n;nt=2*(n+1);A=[];b=[]
    def pos(i): # affine (const, cw, cz) for x,y
        return {'A':((4,-1,0),(3,0,1)),'B':((1,0,1),(3,1,0)),'C':((1,1,0),(2,0,-1)),'D':((4,0,-1),(2,-1,0))}[word[i]]
    for i,c in enumerate(word):
        if c in 'AC':
            for s in list(np.linspace(0,1,K))+[2.0**-j for j in range(1,30)]: # 4z>=2sw-s^2
                r=np.zeros(nv+nt);r[2*i]=2*s;r[2*i+1]=-4;A.append(r);b.append(s*s)
        else:
            r=np.zeros(nv+nt);r[2*i]=-1;r[2*i+1]=2;A.append(r);b.append(0)
    for i in range(n+1):
        for k in(0,1):
            r=np.zeros(nv+nt);c=0
            if i<n: p=pos(i)[k];c+=p[0];r[2*i]+=p[1];r[2*i+1]+=p[2]
            if i>0: p=pos(i-1)[k];c-=p[0];r[2*i-2]-=p[1];r[2*i-1]-=p[2]
            for s in(1,-1):
                q=s*r;q[nv+2*i+k]=-1;A.append(q);b.append(-s*c)
    res=linprog(np.r_[np.zeros(nv),np.ones(nt)],A_ub=np.array(A),b_ub=b,bounds=[(0,1)]*nv+[(0,None)]*nt,method='highs');return res.fun+n+2
a=lambda j:F(2)**(4-6*2**j)
T=lambda r:12*r+15+sum(a(j) for j in range(2*r))+2*a(2*r)
Wd=lambda r:'ABCD'*r+'A'
word=lambda rs:'C'.join(Wd(r) for r in rs)
price=lambda rs:sum(T(r) for r in rs)-F(17,2)*(len(rs)-1)
for rs in((0,),(1,),(2,),(1,1),(0,2),(2,0),(0,0,1),(1,0,2)): print(rs,round(lp(word(rs)),6),round(float(price(rs)),6),end='; ')
print('\n',price((1,1)),float(price((0,2))),T(1).denominator==2**(6*4-5),T(2).denominator==2**(6*16-5),T(3).denominator==2**(6*64-5))
D=lambda r:T(r-1)+T(r+1)-2*T(r)
print('copies',2*F(1,10)//D(2)+1)
for r in range(1,5):
    for t in range(1,4):
        u=word((r,r)*t);v=word((r-1,r+1)*t);L=1
        while Counter(u[i:i+L] for i in range(len(u)-L+1))==Counter(v[i:i+L] for i in range(len(v)-L+1)):L+=1
        assert L==4*r-1,(r,t,L)
for t in range(1,5):
    for tot in range(0,9):
        P={x:price(x) for x in itertools.product(range(tot+1),repeat=t) if sum(x)==tot};m=min(P.values());k=[x for x in P if P[x]==m];s=tot%t
        assert len(k)==math.comb(t,s) and all(max(x)-min(x)<=1 for x in k)
print('patterns and allocations ok')
# afterglow deck and identification
deck={'A':['M1','R3'],'B':['R1','M2'],'C':['R2','M3'],'AB':['L1','M1','R3'],'AC':['R2','L3','M3'],'BC':['R1','L2','M2'],'ABC':['L1','M1','L2']}
def lights(x,y,deck=deck):
    o=[0]*5
    for p in deck[x]:
        for q in deck[y]:
            if p[1]==q[1]: o['LMR'.index(p[0])+'LMR'.index(q[0])]+=1
    return o
for x,y in itertools.combinations_with_replacement(deck,2):
    l=lights(x,y); assert (l[2]==1) if set(x)&set(y) else l==[0,0,0,1,0],(x,y,l)
fl=[next(i for i,v in enumerate(lights(x,y)) if v) for x,y in itertools.combinations(deck,2)];print([fl.count(i) for i in range(5)])
# all decks
rows='123';L3=list(deck)
opts={x:[(m,s) for m in range(3) if 'ABC'[m] in x for s in itertools.product((0,1,2),repeat=3)] for x in L3}
def hol(c): m,s=c;return [(1,m)]+[(0 if s[r]==1 else 2,r) for r in range(3) if s[r]]
H={x:[hol(c) for c in opts[x]] for x in L3}
def li(a,b):
    o=[0]*5
    for c,r in a:
        for d,s in b:
            if r==s:o[c+d]+=1
    return o
cnt=Counter();abc=sorted([(1,0),(0,0),(0,1)])
def rec(i,ch):
    if i==7:
        cnt['all']+=1;dis=[(x,y) for x,y in itertools.combinations(range(7),2) if not set(L3[x])&set(L3[y])]
        ls=[li(ch[x],ch[y]) for x,y in dis]
        if all(l[0]==l[1]==0 for l in ls):
            cnt['dark']+=1
            if all(sum(l) for l in ls):
                cnt['event']+=1
                if all(l==[0,0,0,1,0] for l in ls): cnt['strict']+=1;cnt['abc']+=sorted(ch[L3.index('ABC')])==abc
        return
    for h in H[L3[i]]:
        if li(h,h)[2]!=1: continue
        if all(li(h,ch[j])[2]==(1 if set(L3[i])&set(L3[j]) else 0) for j in range(i)): rec(i+1,ch+[h])
rec(0,[]);print(cnt)
rep=lambda h,u,k:next((i for i in range(k+1) if lights(h,u)[i]),None)
def best(trials,budget):
    """adaptive plan exists identifying all seven within trials and total steps actually taken (stop at first light)"""
    from functools import lru_cache
    @lru_cache(None)
    def V(C,n,b):
        if len(C)<=1:return True
        if n==0:return False
        for u in deck:
            for k in range(0,5):
                g={}
                for h in C:g.setdefault(rep(h,u,k),[]).append(h)
                if len(g)>1 and all((b-(k if x is None else x))>=0 and V(tuple(y),n-1,b-(k if x is None else x)) for x,y in g.items()):return True
        return False
    return V(tuple(deck),trials,budget)
print('two trials',[best(2,b) for b in range(5)],'three',[best(3,b) for b in range(4)],'seven',[best(7,b) for b in range(3)])
