# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import itertools, random, time, sys
from collections import deque
def choice(c,k):
    l=c+c+c
    return l[k] if k<len(l) else None
def sharp(c): return not any((i,True) in c and (i,False) in c for i,_ in c)
class D:
    def __init__(s,N,F):
        s.N=N; s.F=F; s.M=len(F); s.arms=[{3*i+(1 if b else 2) for i,b in c} if sharp(c) else set() for c in F]
        s.st=[[choice(c,k)[0] if c else None for k in range(3)] for c in F]
    def arm(s,r,y): return y in s.arms[r]
    def stop(s,r,k,i): return 0<=r<s.M and s.st[r][k]==i
    def named(s,r,i): return any(s.stop(r,k,i) for k in range(3))
    def window(s,x,z): return 0<=x<8*s.M and 2<=x%8<=3 and 0<=z<=1
    def hollow(s,x,y,z):
        N,M=s.N,s.M
        return ((0<=y<3*N and y%3!=0 and -1-y//3<=x<=8*M and -1<=z<=3+N-y//3) or (0<=y<=3*N and y%3==0 and s.window(x,z))
          or ((y==-1 or y==3*N+1) and 0<=x<8*M and 2<=x%8<=5 and 0<=z<=1) or (y<=-2 and -1-x//8<=y and s.window(x,z))
          or (3*N+2<=y<=3*N+M-x//8 and s.window(x,z)))
    def rod(s,r,x,y,z):
        return z==0 and ((x==8*r+2 and -1-r<=y<=3*s.N+s.M-r) or ((y==-1 or y==3*s.N+1) and x in(8*r+3,8*r+4)) or (s.arm(r,y) and x in (8*r,8*r+1,8*r+3,8*r+4)) or (not s.F[r] and y==-1 and x in(8*r+5,8*r+6)))
    def plate(s,i,x,y,z):
        M=s.M
        return y==3*i+1 and -1-i<=x<=8*M and -1<=z<=3+s.N-i and (x<0 or x==8*M or z==-1 or z>=2 or x%8>=6 or ((x%8<=1 or x%8>=4) and not s.named(x//8,i))
          or (x%8==0 and z==0 and s.stop(x//8,0,i)) or (x%8==5 and z==0 and s.stop(x//8,1,i)) or (x%8 in(0,5) and z==1 and s.stop(x//8,2,i)))
    def room(s,x,y,z):
        N,M=s.N,s.M
        return ((0<=y<3*N and y%3!=0 and x<=8*M and -1<=z<=1 and (-1-y//3<=x or (z==1 and y//3-2*N<=x))) or (0<=y<=3*N and y%3==0 and s.window(x,z))
          or ((y==-1 or y==3*N+1) and 0<=x<8*M and 2<=x%8<=5 and 0<=z<=1) or (y<=-2 and -1-x//8<=y and s.window(x,z))
          or (3*N+2<=y<=3*N+M-x//8 and s.window(x,z)))
    def comb(s,i,x,y,z): return (s.plate(i,x,y,z) and z<=1) or (y==3*i+1 and z==1 and i-2*s.N<=x<-1-i)
    def build(s):
        N,M=s.N,s.M
        R=[(x,y,z) for x in range(-2-2*N,8*M+3) for y in range(-2-M,3*N+M+3) for z in range(-3,N+6)]
        s.H={c for c in R if s.hollow(*c)}; s.Ro={c for c in R if s.room(*c)}
        s.P=[{c for c in R if s.plate(i,*c)} for i in range(N)]; s.C=[{c for c in R if s.comb(i,*c)} for i in range(N)]
        s.Rd=[{c for c in R if s.rod(r,*c)} for r in range(M)]
        B={c for c in R if -1-2*N<=c[0]<=8*M+1 and -1-M<=c[1]<=3*N+M+1 and -2<=c[2]<=2}
        I={c for c in R if -1-2*N<c[0]<8*M+1 and -1-M<c[1]<3*N+M+1 and -2<c[2]<2}
        assert s.Ro<=I
        s.lid={c for c in B if c[2]==2}; s.tray={c for c in B if c[2]<=1 and c not in s.Ro}
def conn(S):
    if not S: return False
    a=next(iter(S)); seen={a}; q=[a]
    while q:
        x,y,z=q.pop()
        for d in((x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1)):
            if d in S and d not in seen: seen.add(d); q.append(d)
    return len(seen)==len(S)
def sh(S,d): return {(x+d[0],y+d[1],z+d[2]) for x,y,z in S}
box=[(a,b,c) for a in range(-9,10) for b in range(-10,11) for c in range(-3,4)]
def fits(S,H):
    out=[]
    l=sorted(S); l=l[:1]+l[-1:]+l
    for d in box:
        if all((x+d[0],y+d[1],z+d[2]) in H for x,y,z in l): out.append(d)
    return out
def column_free(up,low):
    # up raised by any h>=0 never meets low
    top={}
    for x,y,z in low: top.setdefault((x,y),[]).append(z)
    return not any(t>=z for x,y,z in up for t in top.get((x,y),()))
ch=[(i,b) for i in range(3) for b in(False,True)]
rules=[list(c) for n in(1,2,3) for c in itertools.product(ch,repeat=n)]
def test(F,N=3,full=True):
    d=D(N,F); d.build(); M=d.M
    assert all(conn(s) for s in d.C+d.Rd+[d.lid,d.tray]), F
    # places
    pc=[fits(s,d.Ro) for s in d.C]; pp=[fits(s,d.H) for s in d.P]; assert pc==pp,(F,pc,pp)
    rc=[fits(s,d.Ro) for s in d.Rd]; rp=[fits(s,d.H) for s in d.Rd]; assert rc==rp
    for i in range(N):
        for r in range(M):
            for a in pc[i]:
                A=sh(d.C[i],a); B=sh(d.P[i],a)
                for b in rc[r]:
                    G=sh(d.Rd[r],b); assert A.isdisjoint(G)==B.isdisjoint(G),(F,i,r,a,b)
    # assembly
    n=0
    for s in itertools.product((0,1),repeat=N):
        if all((lambda l:s[l[0]]==int(l[1]))(choice(c,2)) for c in F):
            n+=1
            L=[d.tray]+[sh(d.C[i],(0,s[i],0)) for i in range(N)]+[sh(d.Rd[r],(0,0,1)) for r in range(M)]+[d.lid]
            for k in range(1,len(L)):
                for j in range(k): assert column_free(L[k],L[j]),(F,s,k,j)
            full_=set().union(*L); assert len(full_)==sum(map(len,L))
    return n
t=time.time(); cnt=0
for c in rules: cnt+=test([c])
print(len(rules),"rules alone, arrangements put together",cnt,round(time.time()-t,1),"s")
random.seed(1); t=time.time(); k=0; n=0
while time.time()-t<50:
    F=[random.choice(rules) for _ in range(3)]; n+=test(F); k+=1
print(k,"boxes with three rods, arrangements",n)
# trapped: relative shifts of rod against a whole old plate
def free(N,F,i,r,lim=14):
    d=D(N,F); d.build(); P=d.P[i]; R=d.Rd[r]; s0=(0,0,0)
    st=[s for s in itertools.product((0,1),(0,-1),(0,1)) if P.isdisjoint(sh(R,s))]
    seen=set(st); q=deque(st)
    while q:
        s=q.popleft()
        if max(map(abs,s))>lim: return True
        for e in((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
            n=(s[0]+e[0],s[1]+e[1],s[2]+e[2])
            if n not in seen and P.isdisjoint(sh(R,n)): seen.add(n); q.append(n)
    return len(seen)
print("old N=2 M=1 rule names plate 0, plate 1:",free(2,[[(0,True)]],1,0),"plate 0:",free(2,[[(0,True)]],0,0))
print("old N=1:",free(1,[[(0,True)]],0,0))
