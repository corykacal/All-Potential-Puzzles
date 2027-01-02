# In region R (A1 no bell, B1 no mush), do D-nonincreasing steps (single turns in R, and T^{+-1} in R) always reach D=0?
import sys
from comp import places,multis,turn,moves
def go(N1,c1,N2,c2,p,b,m,useT=True,raise_ok=0):
    A,B=places(N1,c1,N2,c2)
    def inR(s): return all(s[A[i]]!='b' for i in range(1,c1)) and all(s[B[i]]!='m' for i in range(1,c2))
    def D(s):
        x,y=s[0],s[c1]
        return sum(s[A[i]]=='b' for i in range(c1+1,N1))+sum(s[B[i]]=='m' for i in range(c2+1,N2))+(x!='.' and y!='.' and x!=y)
    Ai=[A[i] for i in range(1,N1) if i!=c1]; Bi=[B[i] for i in range(1,N2) if i!=c2]
    def T(s,d):
        # A-int by -d, B-int by +d
        t=list(s)
        for L,e in((Ai,-d),(Bi,d)):
            for k in range(len(L)): t[L[(k+e)%len(L)]]=s[L[k]]
        return ''.join(t)
    def nb(s):
        for k,y in moves(s,A,B):
            if inR(y): yield k,y
        if useT and s[0]=='.':
            if s[A[1]]!='b' and s[B[-1]]!='m':
                y=T(s,1)
                if inR(y): yield 'T',y
            if s[A[-1]]!='b' and s[B[1]]!='m':
                y=T(s,-1)
                if inR(y): yield 't',y
    R=[s for s in multis(p,b,m) if inR(s)]
    d={s:D(s) for s in R}
    # process by D level: reverse reach from lower
    good=set(s for s in R if d[s]==0)
    radj={s:[] for s in R}
    for s in R:
        for k,y in nb(s):
            if d[y]<=d[s]+raise_ok: radj[y].append(s)
    st=list(good)
    while st:
        y=st.pop()
        for s in radj[y]:
            if s not in good: good.add(s);st.append(s)
    bad=[s for s in R if s not in good]
    return A,B,R,bad,d
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2]); ps=list(map(int,sys.argv[3].split(',')))
    for N1 in range(3,hi):
      for N2 in range(3,N1+1):
        n=N1+N2-2
        if not lo<=n<=hi or N1-N2>1: continue
        for c1 in range(1,N1):
          for c2 in range(1,N2):
            ex=(c1==1 and __import__('math').gcd(c2,N2)>1) or (c2==1 and __import__('math').gcd(c1,N1)>1) or (2*c2==N2 and 2*c1<=N1) or (2*c1==N1 and 2*c2<=N2)
            if ex: continue
            for p in ps:
              for bm in ([(N2-1,N1-2),(N2-2,N1-1)] if p==1 else [(N1-2,N2-2)]):
                r=[]
                for uT in (False,True):
                    A,B,R,bad,d=go(N1,c1,N2,c2,p,*bm,useT=uT and min(c1,c2)>1 and c1<N1-1 and c2<N2-1)
                    r.append(len(bad))
                print(N1,c1,N2,c2,'pbm',p,*bm,'R',len(R),'stuck without T',r[0],'with T',r[1], bad[:2] if r[1] else '')
