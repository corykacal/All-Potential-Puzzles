# do two random elements generate se(3)^n as a Lie algebra?  exact ranks mod a large prime
import random
P=2**31-1
def cr(a,b): return [(a[1]*b[2]-a[2]*b[1])%P,(a[2]*b[0]-a[0]*b[2])%P,(a[0]*b[1]-a[1]*b[0])%P]
def br(x,y,n):
    r=[]
    for i in range(n):
        w,v=x[6*i:6*i+3],x[6*i+3:6*i+6]; W,V=y[6*i:6*i+3],y[6*i+3:6*i+6]
        a=cr(w,W); b=cr(w,V); c=cr(W,v)
        r+=a+[(b[k]-c[k])%P for k in range(3)]
    return r
class Sp:
    def __init__(s): s.rows={}
    def add(s,v):
        v=v[:]
        for p,r in s.rows.items():
            if v[p]:
                f=v[p]; v=[(a-f*b)%P for a,b in zip(v,r)]
        for p,a in enumerate(v):
            if a:
                i=pow(a,-1,P); s.rows[p]=[x*i%P for x in v]; 
                for q in list(s.rows):
                    if q!=p and s.rows[q][p]:
                        f=s.rows[q][p]; s.rows[q]=[(x-f*y)%P for x,y in zip(s.rows[q],s.rows[p])]
                return True
        return False
random.seed(1)
for n in (1,2,3,4):
    g=[[random.randrange(P) for _ in range(6*n)] for _ in range(2)]
    S=Sp(); q=[]
    for x in g:
        if S.add(x): q.append(x)
    i=0
    while i<len(q):
        for x in g:
            z=br(x,q[i],n)
            if S.add(z): q.append(z)
        i+=1
    print(n,6*n,len(S.rows))
