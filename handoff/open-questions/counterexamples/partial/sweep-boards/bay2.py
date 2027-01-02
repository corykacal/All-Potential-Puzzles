# Passing Bay: fewest beats, then fewest exchanges among those, with a witness
def solve(n,zcap=None):
    M=[('X',1,0),('Y',0,1),('D',1,1),('x',-1,0),('y',0,-1),('d',-1,-1)]
    def ok(k,p,q): return {'X':p<n,'Y':q<p,'D':q<p<n,'x':p-1>=q,'y':q>0,'d':0<q<p}[k]
    cur={(0,0,0):(0,'')}
    for t in range(1,2*n+1):
        nx={}
        for (p,q,z),(c,w) in cur.items():
            for k,a,b in M:
                if ok(k,p,q):
                    s=(p+a,q+b,z+p*b-q*a);e=c+abs(a)+abs(b)
                    if abs(s[0]-n)+abs(s[1]-n)>2*(2*n-t): continue
                    if s not in nx or e<nx[s][0]: nx[s]=(e,w+k)
        cur=nx
        if (n,n,n) in cur: return t,cur[(n,n,n)]
def replay(n,w):
    p=q=z=0
    for k in w:
        a,b={'X':(1,0),'Y':(0,1),'D':(1,1),'x':(-1,0),'y':(0,-1),'d':(-1,-1)}[k]
        if k in'XYD': assert p+a<=n and q<p+(k=='X') and (k!='D' or q<p)
        else: assert (p-1>=q if k=='x' else q>0 if k=='y' else 0<q<p)
        z+=p*b-q*a;p+=a;q+=b;assert 0<=q<=p<=n
    return p,q,z
for n in range(1,17):
    t,(e,w)=solve(n); print(n,2*n,t,e,w,replay(n,w)==(n,n,n))
