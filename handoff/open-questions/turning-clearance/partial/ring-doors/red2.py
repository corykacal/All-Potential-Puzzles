import sys
from math import gcd
from red import go
lo,hi=int(sys.argv[1]),int(sys.argv[2]); ps=list(map(int,sys.argv[3].split(',')))
for N1 in range(3,hi):
  for N2 in range(3,N1+1):
    n=N1+N2-2
    if not lo<=n<=hi or N1-N2>1: continue
    for c1 in range(1,N1):
      for c2 in range(1,N2):
        ex=(c1==1 and gcd(c2,N2)>1) or (c2==1 and gcd(c1,N1)>1) or (2*c2==N2 and 2*c1<=N1) or (2*c1==N1 and 2*c2<=N2)
        if ex: continue
        for p in ps:
          for bm in ([(N2-1,N1-2)] if p==1 else [(N1-2,N2-2)]):
            r=[]
            for ro in (0,1,2,9):
                A,B,R,bad,d=go(N1,c1,N2,c2,p,*bm,useT=min(c1,c2)>1 and c1<N1-1 and c2<N2-1,raise_ok=ro)
                r.append(len(bad))
            if r[0]: print(N1,c1,N2,c2,'pbm',p,*bm,'R',len(R),'stuck with raise 0,1,2,9:',r)
