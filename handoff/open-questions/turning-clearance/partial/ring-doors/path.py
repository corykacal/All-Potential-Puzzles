import sys
from collections import deque
from comp import places,turn
N1,c1,N2,c2=map(int,sys.argv[1:5]); X,Y,A1,A2,B1,B2=sys.argv[5:11]
A,B=places(N1,c1,N2,c2);n=N1+N2-2
IA=[A[i] for i in range(1,N1) if i!=c1];IB=[B[i] for i in range(1,N2) if i!=c2]
s=['?']*n;s[0]=X;s[c1]=Y
for i,ch in enumerate(A1+A2):s[IA[i]]=ch
for i,ch in enumerate(B1+B2):s[IB[i]]=ch
s=''.join(s)
def Dz(s):
    x,y=s[0],s[c1];return sum(s[A[i]]=='b' for i in range(c1+1,N1))+sum(s[B[i]]=='m' for i in range(c2+1,N2))+(x!='.' and y!='.' and x!=y)
def pol(s):
    x=s[0] if s[0]!='.' else s[c1]
    return ('b',turn(s,B,1)) if x=='b' else ('a',turn(s,A,1))
memo={}
def lim(s):
    p=[];on=set();x=s
    while x not in memo and x not in on: on.add(x);p.append(x);x=pol(x)[1]
    if x in memo:d=memo[x]
    else:
        d=Dz(x);y=pol(x)[1]
        while y!=x:d=min(d,Dz(y));y=pol(y)[1]
    for q in p:memo[q]=d
    return d
def fmt(s):
    f=lambda L:''.join(s[x] for x in L)
    w=sum(s[x]=='b' for x in IA)+sum(s[x]=='m' for x in IB)
    return 'X=%s Y=%s A=%s|%s B=%s|%s Dz=%d w=%d lim=%d'%(s[0],s[c1],f(A[1:c1]),f(A[c1+1:]),f(B[1:c2]),f(B[c2+1:]),Dz(s),w,lim(s))
def nb(s):
    k,y=pol(s);yield k,y
    for R,k in((A,'a'),(B,'b')):
        y=turn(s,R,-1)
        if pol(y)[1]==s: yield k+'-',y
    if s[0]=='.':
        if s[A[1]]!='b' and s[B[-1]]!='m': yield 'T',turn(turn(s,IA,-1),IB,1)
        if s[A[-1]]!='b' and s[B[1]]!='m': yield 'T-',turn(turn(s,IA,1),IB,-1)
D0=lim(s);par={s:None};q=deque([s])
while q:
    x=q.popleft()
    if lim(x)<D0:
        P=[]
        while par[x]:P.append((par[x][0],x));x=par[x][1]
        print('start',fmt(s))
        for k,y in reversed(P):print(k,fmt(y))
        break
    for k,y in nb(x):
        if y not in par and lim(y)<=D0:par[y]=(k,x);q.append(y)
else:print('stuck',len(par),fmt(s))
