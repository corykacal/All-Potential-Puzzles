# Sanity checks for the plate audit. Unit cells. No proof.
from itertools import product
from math import sqrt, asin, degrees
def window(M,x,z): return 0<=x<8*M and 2<=x%8<=3 and 0<=z<=1
def hollow(N,M,x,y,z):
    return ((0<=y<3*N and y%3!=0 and -1-y//3<=x<=8*M and -1<=z<=3+N-y//3) or
     (0<=y<=3*N and y%3==0 and window(M,x,z)) or
     (y in(-1,3*N+1) and 0<=x<8*M and 2<=x%8<=5 and 0<=z<=1) or
     (y<=-2 and -1-x//8<=y and window(M,x,z)) or
     (3*N+2<=y<=3*N+M-x//8 and window(M,x,z)))
def rod(N,M,r,arms):
    c=set()
    for y in range(-1-r,3*N+M-r+1): c.add((8*r+2,y,0))
    for y in(-1,3*N+1): c|={(8*r+3,y,0),(8*r+4,y,0)}
    for y in arms: c|={(8*r+x,y,0) for x in(0,1,3,4)}
    return c
def choice(c,k): return (c*3)[k]
def plate(N,M,F,i):
    c=set()
    def stop(r,k): return choice(F[r],k)[0]==i
    for x in range(-1-i,8*M+1):
        for z in range(-1,4+N-i):
            r,t=x//8,x%8
            if x<0 or x==8*M or z==-1 or z>=2 or t>=6: c.add((x,3*i+1,z)); continue
            named=any(stop(r,k) for k in range(3))
            if (t<=1 or t>=4) and not named: c.add((x,3*i+1,z))
            if (t==0 and z==0 and stop(r,0)) or (t==5 and z==0 and stop(r,1)) or (t in(0,5) and z==1 and stop(r,2)): c.add((x,3*i+1,z))
    return c
def arms(F,r): return [3*i+(1 if b else 2) for i,b in set(F[r])]
def sh(s,d): return {(a+d[0],b+d[1],c+d[2]) for a,b,c in s}
def readings(N,F,rev):
    M=len(F); P=[plate(N,M,F,i) for i in range(N)]
    R=[]
    for lane in range(M):
        src=M-1-lane if rev else lane
        b=rod(N,M,src,arms(F,src))
        if rev: b={(x+8*(lane-src),3*N-y,-z) for x,y,z in b}
        R.append(b)
    out=set()
    for bits in product((0,1),repeat=N):
        pl=[sh(P[i],(0,bits[i],0)) for i in range(N)]
        ok=True
        for b in R:
            good=False
            for p,q in product((0,1),repeat=2):
                s=sh(b,(p,0,q))
                if all(hollow(N,M,*c) for c in s) and all(not(s&q2) for q2 in pl): good=True;break
            if not good: ok=False;break
        if ok: out.add(bits)
    return sorted(out)
for N,F in [(1,[[(0,1)]]),(2,[[(0,1)],[(1,1)]]),(2,[[(0,1),(1,1)],[(0,0),(1,0)]]),(2,[[(0,1)],[(0,1),(1,1)]])]:
    print(N,F,'correct',readings(N,F,False),'all rods reversed',readings(N,F,True))
q=(12-sqrt(24))/20
print('max sine of roll',q,'angle',degrees(asin(q)),'check',sqrt(1-q*q)+3*q)
for m,N in [(1,1),(2,2),(8,6),(64,65)]:
    L=max(8,8*m+N+2,3*N+m+2,N+5); print('m,N',m,N,'L',L,'d',1e-6/L,'mm at 10mm cells',1e-5/L)
# constants of plate_turn_bounds
h=3e-5/8
q=.4067;c=sqrt(1-q*q); print('c',c,'X up',3-2.4*c+.1*q,'X lo',1.99-1.9+0,'Z',.4*c-1.9*q-.01,'.2c',.2*c,'sep',sqrt(3)*.033)
