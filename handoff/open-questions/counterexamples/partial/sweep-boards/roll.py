import itertools
from collections import deque
def roll(o,d): # o=(E,N,U,W,S,Dn) labels
    E,N,U,W,S,D=o
    return {'E':(U,N,W,D,S,E),'W':(D,N,E,U,S,W),'N':(E,U,S,W,D,N),'S':(E,D,N,W,U,S)}[d]
I=(0,1,2,3,4,5)
T=dict(X='SEESEENN',Y='SESEENEN',Z='SEESENNE',R='SESENEEN',Q='SESENENE',I='SSEEEENN',A='SSEEENEN',B='SSEENENE',C='SSENEEEN',D='SESEENNE',F='SESENNEE',G='SSENENEE')
def app(o,w):
    for c in w:o=roll(o,c)
    return o
print('distinct lower results',len({app(I,w) for w in T.values()}),'upper identity',app(I,'NNEEEESS')==I, 'conn4',app(I,'EEEE')==I)
V={'E':(1,0),'W':(-1,0),'N':(0,1),'S':(0,-1)}
op=dict(E='W',W='E',N='S',S='N')
def game(tiles,q=0,conn=4):
    L=8+4*q;n=len(tiles);adj={}
    def lane(w,x0,tag,i):
        w=w.replace('E','\0',1).replace('E','E'*(1+4*q),1).replace('\0','E')
        p=(x0,0);pts=[p]
        for c in w:
            r=(p[0]+V[c][0],p[1]+V[c][1]);
            adj.setdefault(p,{})[c]=r;adj.setdefault(r,{})[op[c]]=p;p=r;pts.append(p)
        return pts
    low=[];x=0
    for i,t in enumerate(tiles):
        lane('NNEEEESS',x,'u',i);P=lane(T[t],x,'l',i);low.append(P)
        x=P[-1][0];assert P[-1][1]==0
        for _ in range(conn):
            adj.setdefault((x,0),{})['E']=(x+1,0);adj.setdefault((x+1,0),{})['W']=(x,0);x+=1
    idx={}
    for i,P in enumerate(low):
        for k,p in enumerate(P): 
            if 0<k<len(P)-1: idx[p]=(i,k)
    left={P[0]:i for i,P in enumerate(low)};right={P[-1]:i for i,P in enumerate(low)}
    first={P[1]:i for i,P in enumerate(low)}
    st=((0,0),I,0,0);D={st:0};dq=deque([st])
    while dq:
        s=dq.popleft();p,o,m,f=s
        if p==(x,0) and o==I and m==2**n-1:return D[s]
        for c,r in adj[p].items():
            f2=0;m2=m
            if r in idx: f2=1 if (p in left and idx[r]==(left[p],1)) else (f if p in idx else 0)
            elif p in idx and f and r in right and idx[p]==(right[r],len(low[0])-2): m2=m|1<<right[r]
            t=(r,roll(o,c),m2,f2)
            if t not in D:D[t]=D[s]+1;dq.append(t)
for q in(0,1,2):
    L=8+4*q
    print('q',q,{''.join(t):game(t,q) for t in sorted(set(itertools.permutations('XXRQ')))},'claimed',4*(L+4),4*(L+4)+4*L)
def groups(ax,w):
    v=dict(X=1,Y=2,Z=3);n=len(ax);W=[]
    for b in range(2**n):
        s=0
        for i in range(n):
            if b>>i&1:s^=v[ax[i]]
        if s==0:W.append(b)
    S=set(W);g=0
    while S:
        g+=1;st=[S.pop()]
        while st:
            b=st.pop()
            for i in range(n-w+1 if n>w else 1):
                for k in range(1,2**min(w,n)):
                    t=b^(k<<i)
                    if t in S:S.discard(t);st.append(t)
    return len(W),g
def law(ax,w):
    r=[len(list(g)) for _,g in itertools.groupby(ax)]
    return 2**sum(x>=w-1 for x in r[1:-1])
bad=c=0
for n in range(1,10):
    for ax in itertools.product('XYZ',repeat=n):
        if ax[0]!='X':continue
        for w in range(2,n+1):
            c+=1;bad+=groups(ax,w)[1]!=law(ax,w)
print('window law cases',c,'bad',bad,[groups('XXYYZZ',w) for w in(2,3,4)],[groups('XYZXYZ',w) for w in(2,3,4)])
