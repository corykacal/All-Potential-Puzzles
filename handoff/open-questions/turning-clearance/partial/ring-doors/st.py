import sys
from red import go
N1,c1,N2,c2,p,b,m,ro=map(int,sys.argv[1:9])
A,B,R,bad,d=go(N1,c1,N2,c2,p,b,m,True,ro)
print(len(R),len(bad))
def fmt(s):
    f=lambda L:''.join(s[x] for x in L)
    return 'X=%s Y=%s A1=%s A2=%s B1=%s B2=%s'%(s[0],s[c1],f(A[1:c1]),f(A[c1+1:]),f(B[1:c2]),f(B[c2+1:]))
k=0
for s in bad:
    if s[0]=='.':
        print(fmt(s),'D',d[s]);k+=1
        if k>45:break
