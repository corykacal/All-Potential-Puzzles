# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import itertools,sys
from collections import deque
# rules: list of lists of (piece, bool)
def setup(N,F,v2):
    M=len(F)
    choice=lambda c,k:(c*3)[k] if c else None
    sharp=lambda c: not any((i,not b) in c for (i,b) in c)
    arm=lambda r,y: sharp(F[r]) and any(y==3*i+(1 if b else 2) for (i,b) in F[r])
    stop=lambda r,k,i: bool(F[r]) and choice(F[r],k)[0]==i
    named=lambda r,i: any(stop(r,k,i) for k in range(3))
    spoiled=lambda r: F[r]==[]
    X=range(-3-N,8*M+4); Y=range(-3-M,3*N+M+4)
    if not v2:
        lo=(-1-N,-1-M,-2); hi=(8*M+1,3*N+M+1,N+4)
        win=lambda x,z:0<=x<8*M and 2<=x%8<=3 and 0<=z<=1
        def hol(x,y,z):
            return ((0<=y<3*N and y%3!=0 and -1-y//3<=x<=8*M and -1<=z<=3+N-y//3) or
              (0<=y<=3*N and y%3==0 and win(x,z)) or
              (y in(-1,3*N+1) and 0<=x<8*M and 2<=x%8<=5 and 0<=z<=1) or
              (y<=-2 and -1-x//8<=y and win(x,z)) or (3*N+2<=y<=3*N+M-x//8 and win(x,z)))
        def rod(r):
            s=set()
            for y in range(-1-r,3*N+M-r+1): s.add((8*r+2,y,0))
            for y in(-1,3*N+1): s|={(8*r+3,y,0),(8*r+4,y,0)}
            for y in Y:
                if arm(r,y): s|={(8*r+k,y,0) for k in(0,1,3,4)}
            if spoiled(r): s|={(8*r+5,-1,0),(8*r+6,-1,0)}
            return s
        def plate(i):
            s=set()
            for x in range(-1-i,8*M+1):
                for z in range(-1,3+N-i+1):
                    if (x<0 or x==8*M or z==-1 or z>=2 or x%8>=6 or ((x%8<=1 or x%8>=4) and not named(x//8,i)) or
                        (x%8==0 and z==0 and stop(x//8,0,i)) or (x%8==5 and z==0 and stop(x//8,1,i)) or
                        (x%8 in(0,5) and z==1 and stop(x//8,2,i))): s.add((x,3*i+1,z))
            return s
        F0=-2
    else:
        lo=(-1-N,-1-M,-3); hi=(8*M+1,3*N+M+1,N+4)
        nar=lambda x,z:0<=x<8*M and 2<=x%8<=3 and 0<=z<=1
        win=lambda x,z:0<=x<8*M and x%8<=5 and -1<=z<=2
        def hol(x,y,z):
            return ((0<=y<3*N and y%3!=0 and -1-y//3<=x<=8*M and -2<=z<=3+N-y//3) or
              (0<=y<=3*N and y%3==0 and win(x,z)) or
              (y in(-1,3*N+1) and 0<=x<8*M and x%8<=5 and 0<=z<=1) or
              (y<=-2 and -1-x//8<=y and nar(x,z)) or (3*N+2<=y<=3*N+M-x//8 and nar(x,z)))
        def rod(r):
            s=set()
            for y in range(-1-r,3*N+M-r+1): s.add((8*r+2,y,0))
            for y in(-1,3*N+1): s|={(8*r+k,y,0) for k in range(5)}
            for y in Y:
                if arm(r,y): s|={(8*r+k,y,0) for k in range(5)}
            if spoiled(r): s|={(8*r+5,-1,0),(8*r+6,-1,0)}
            return s
        def plate(i):
            s=set()
            for x in range(-1-i,8*M+1):
                for z in range(-2,3+N-i+1):
                    if (x<0 or x==8*M or z==-2 or z>=3 or x%8>=6 or
                        (x%8==0 and z==0 and stop(x//8,0,i)) or (x%8==5 and z==0 and stop(x//8,1,i)) or
                        (x%8 in(0,5) and z==1 and stop(x//8,2,i))): s.add((x,3*i+1,z))
            return s
        F0=-3
    left=lambda i:6*(i%3); right=lambda i:6*(i%3)+3
    reach=2
    def slot(x,y,z):
        return (z==F0 and 0<=y<3*N and y%3!=0 and left(y//3)<=x<=right(y//3)) or (y==-1 and F0<=z<=-1 and 0<=x<8*M and 4<=x%8<=5)
    tab=lambda i:{(x,3*i+1,z) for x in range(left(i),right(i)+1) for z in range(F0-reach,F0+1)}
    peg=lambda r:{(8*r+4,-1,z) for z in range(F0-1-reach,0)}
    return N,M,lo,hi,hol,slot,[plate(i) for i in range(N)]+[rod(r) for r in range(M)],[tab(i) for i in range(N)]+[peg(r) for r in range(M)]
sh=lambda s,d:{(x+d[0],y+d[1],z+d[2]) for(x,y,z) in s}
def flood(s):
    s=set(s);st=[next(iter(s))];seen={st[0]}
    while st:
        x,y,z=st.pop()
        for d in((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
            n=(x+d[0],y+d[1],z+d[2])
            if n in s and n not in seen: seen.add(n);st.append(n)
    return len(seen)==len(s)
def check(N,F,v2):
    N,M,lo,hi,hol,slot,S,G=setup(N,F,v2)
    block=[(x,y,z) for x in range(lo[0],hi[0]+1) for y in range(lo[1],hi[1]+1) for z in range(lo[2],hi[2]+1)]
    H={c for c in block if hol(*c)}; SL={c for c in block if slot(*c)}
    assert all(lo[k]<c[k]<hi[k] for c in H for k in range(3))
    walls=set(block)-H-SL
    P=N+M
    R=range(-9*M-4,9*M+5); RY=range(-3*N-2*M-4,3*N+2*M+5); RZ=range(-N-8,N+9)
    def rest(s,space):
        c=sorted(s); pts=[c[0],c[-1],min(s,key=lambda c:c[2]),max(s,key=lambda c:c[2])]
        return {d for d in itertools.product(R,RY,RZ) if all((p[0]+d[0],p[1]+d[1],p[2]+d[2]) in space for p in pts) and sh(s,d)<=space}
    D=[rest(S[p],H) for p in range(P)]; D2=[rest(S[p],H|SL) for p in range(P)]
    assert D==D2,("bars",D,D2)
    inb=lambda c:all(lo[k]<=c[k]<=hi[k] for k in range(3))
    for p in range(P):
        for d in D[p]:
            assert all((c in H) or (c in SL) or not inb(c) for c in sh(G[p],d)),("runs",p,d)
            for q in range(P):
                if q!=p:
                    for e in D[q]: assert not sh(G[p],d)&(sh(S[q],e)|sh(G[q],e)),("free",p,q)
    fits=[a for a in itertools.product(*[sorted(d) for d in D]) if all(not sh(S[p],a[p])&sh(S[q],a[q]) for p in range(P) for q in range(p))]
    fs=set(fits)
    # expected: positions meeting rules
    want={s for s in itertools.product((0,1),repeat=N) if all(any(bool(s[i])==b for(i,b) in c) for c in F)}
    got={tuple(a[i][1] for i in range(N)) for a in fits}
    assert got==want,(got,want)
    T=[S[p]|G[p] for p in range(P)]
    full=lambda a: all(all((not inb(c)) or c in H or c in SL for c in sh(T[p],a[p])) for p in range(P)) and all(not sh(T[p],a[p])&sh(T[q],a[q]) for p in range(P) for q in range(p))
    dirs=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
    import functools
    seen=set()
    if fits:
      # every push of a group from every full arrangement ends in a full arrangement of the closed box or is blocked
      memo={}
      def okp(p,d):
        if (p,d) not in memo: memo[p,d]=all((not inb(c)) or c in H or c in SL for c in sh(T[p],d))
        return memo[p,d]
      pair={}
      def okpq(p,d,q,e):
        k=(p,d,q,e)
        if k not in pair: pair[k]=not sh(T[p],d)&sh(T[q],e)
        return pair[k]
      for a in fits:
        for m in range(1,2**P):
          for v in dirs:
            b=tuple((a[p][0]+v[0],a[p][1]+v[1],a[p][2]+v[2]) if m>>p&1 else a[p] for p in range(P))
            ok=all(okp(p,b[p]) for p in range(P)) and all(okpq(p,b[p],q,b[q]) for p in range(P) for q in range(p))
            assert ok==(b in fs),("push",a,b,ok)
    assert flood(walls); assert all(flood(t) for t in T)
    print("v2" if v2 else "v1","N",N,"M",M,"places",[len(d) for d in D],"fits",len(fits),"walls",len(walls),"ok")
    # assembly
    for a in fits:
        if not v2:
            pcs=[({c for c in walls if c[2]>=1},0)]+[({c for c in sh(T[i],a[i]) if c[2]>=1},1) for i in range(N)]+[(sh(T[N+r],a[N+r]),2) for r in range(M)]+[({c for c in sh(T[i],a[i]) if c[2]<=0},3) for i in range(N)]+[({c for c in walls if c[2]<=0},4)]
            for c,_ in pcs: assert flood(c)
            for (c,t) in pcs:
                for (e,u) in pcs:
                    if c is not e and t<=u:
                        for h in range(0,N+14): assert not sh(c,(0,0,h))&e
        else:
            front={c for c in walls if c[1]<=-1}; back={c for c in walls if c[1]>=3*N+1}
            mid={c for c in walls if 0<=c[1]<=3*N}; tray={c for c in mid if c[2]<=2}; lid=mid-tray
            for c in (front,back,tray,lid): assert flood(c)
            order=[(front,[(0,-k,0) for k in range(0,40)]),(back,[(0,k,0) for k in range(0,40)])]
            for r in range(M):
                q=a[N+r][2]; z=(-1 if q==0 else 1)
                order.append((sh(T[N+r],a[N+r]),[(0,0,0),(0,0,z)]+[(0,-k,z) for k in range(1,60)]))
            order.append((lid,[(0,0,k) for k in range(30)]))
            for i in range(N): order.append((sh(T[i],a[i]),[(0,0,k) for k in range(30)]))
            order.append((tray,[(0,0,0)]))
            for j,(c,path) in enumerate(order):
                for (e,_) in order[j+1:]:
                    for d in path: assert not sh(c,d)&e,("open",j,d,a)
    print("  assembly ok")
if __name__=="__main__":
    F1=[[(0,True),(1,False),(2,True)],[(0,False),(2,False)]]
    for v2 in(False,True):
        check(3,F1,v2)
        check(3,[[(0,True),(1,True),(2,True)],[(1,False)]],v2)
        check(2,[[(0,True),(0,False)],[(1,True),(0,False)]],v2)
