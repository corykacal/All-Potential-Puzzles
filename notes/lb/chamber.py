# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# Brute force test of the side chamber: places of all parts, conflicts, turn graph.
import itertools, sys
def sharp(c): return all(not ((i,True) in c and (i,False) in c) for i,_ in c)
def box(N,F,l,b):
    M=len(F); X=8*M
    def choice(c,k):
        cc=c+c+c
        return cc[k] if k<len(cc) else None
    def stop(r,k,i):
        if not(0<=r<M): return False
        q=choice(F[r],k); return q is not None and q[0]==i
    def arm(r,y):
        return 0<=r<M and sharp(F[r]) and any(y==3*i+(1 if v else 2) for i,v in F[r])
    def spoiled(r): return not(0<=r<M) or F[r]==[]
    def named(r,i): return any(stop(r,k,i) for k in range(3))
    def window(x,z): return 0<=x<X and 2<=x%8<=3 and 0<=z<=1
    def hollow(x,y,z):
        return ((0<=y<3*N and y%3!=0 and -1-y//3<=x<=X and -1<=z<=3+N-y//3) or
            (0<=y<=3*N and y%3==0 and window(x,z)) or
            (y in(-1,3*N+1) and 0<=x<X and 2<=x%8<=5 and 0<=z<=1) or
            (y<=-2 and -1-x//8<=y and window(x,z)) or
            (3*N+2<=y and y<=3*N+M-x//8 and window(x,z)))
    def rod(r):
        s=set()
        for y in range(-1-r,3*N+M-r+1): s.add((8*r+2,y,0))
        for y in(-1,3*N+1):
            s.add((8*r+3,y,0)); s.add((8*r+4,y,0))
        for y in range(0,3*N):
            if arm(r,y):
                for d in(0,1,3,4): s.add((8*r+d,y,0))
        if spoiled(r): s.add((8*r+5,-1,0)); s.add((8*r+6,-1,0))
        return s
    def plate(i):
        s=set(); y=3*i+1
        for x in range(-1-i,X+1):
            for z in range(-1,3+N-i+1):
                if (x<0 or x==X or z==-1 or z>=2 or x%8>=6 or ((x%8<=1 or 4<=x%8) and not named(x//8,i)) or
                    (x%8==0 and z==0 and stop(x//8,0,i)) or (x%8==5 and z==0 and stop(x//8,1,i)) or
                    (x%8 in(0,5) and z==1 and stop(x//8,2,i))): s.add((x,y,z))
        return s
    old=set()
    for x in range(-3-N,X+4):
        for y in range(-4-M,3*N+M+5):
            for z in range(-4,N+8):
                if hollow(x,y,z): old.add((x,y,z))
    Yl=3*l+1; Yb=3*b+1; T=3+N-l; H=N+6
    lo,hi=min(Yl,Yb),max(Yl,Yb)
    lifter={(X,Yb,z) for z in range(-4,-1)}|{(x,Yb,-4) for x in range(X,X+3)}|{(X+2,Yb,z) for z in range(-4,H)}
    pawl={(X,Yl,z) for z in range(T,H+1)}|{(x,Yl,H) for x in range(X,X+3)}|{(X+2,y,H) for y in range(lo,hi+1)}
    up=lambda s:{(x,y,z+1) for x,y,z in s}
    room=(lifter|up(lifter)|pawl|up(pawl))-{(X,Yl,T),(X,Yb,-1)}
    return old,room,[plate(i) for i in range(N)],[rod(r) for r in range(M)],pawl,lifter
def fits_places(part,hol):
    cs=sorted(part); c0=cs[0]; out=[]
    for h in hol:
        d=(h[0]-c0[0],h[1]-c0[1],h[2]-c0[2])
        if all((x+d[0],y+d[1],z+d[2]) in hol for x,y,z in cs): out.append(d)
    return sorted(out)
def sh(part,d): return {(x+d[0],y+d[1],z+d[2]) for x,y,z in part}
def test(N,F,l,b,verbose=False):
    old,room,plates,rods,pawl,lifter=box(N,F,l,b)
    new=old|room
    assert not (old&room), 'room meets old'
    for i,p in enumerate(plates):
        assert fits_places(p,new)==[(0,0,0),(0,1,0)],('plate',i,fits_places(p,new))
    for r,p in enumerate(rods):
        want=[] if F[r]==[] else [(0,0,0),(0,0,1),(1,0,0),(1,0,1)]
        assert fits_places(p,new)==want,('rod',r,fits_places(p,new))
    for nm,p in(('pawl',pawl),('lifter',lifter)):
        assert fits_places(p,new)==[(0,0,0),(0,0,1)],(nm,fits_places(p,new))
    # conflicts of the two new parts
    for u in(0,1):
        P=sh(pawl,(0,0,u)); E=sh(lifter,(0,0,u))
        for i,p in enumerate(plates):
            for s in(0,1):
                Q=sh(p,(0,s,0))
                assert bool(P&Q)==(i==l and s==0 and u==0),('pawl-plate',i,s,u)
                assert bool(E&Q)==(i==b and s==0 and u==1),('lifter-plate',i,s,u)
        for p in rods:
            for d in [(0,0,0),(0,0,1),(1,0,0),(1,0,1)]:
                assert not(P&sh(p,d)) and not(E&sh(p,d))
        for v in(0,1):
            assert bool(P&sh(lifter,(0,0,v)))==(u==0 and v==1),('pawl-lifter',u,v)
    return True
n=0
for N in(2,3,4):
    for l,b in itertools.permutations(range(N),2):
        Fs=[[],[[(0,True),(1,False),(N-1,True)]],[[(0,True),(1,False)],[(N-1,False)]],[[(0,True)],[]]]
        for F in Fs:
            test(N,F,l,b); n+=1
print('geometry ok in',n,'boxes')
