import sys; sys.path.insert(0,'/home/user/swarm/o_powers/lab')
import two_quaternions as q
def order(a,p):
    b=a;n=1
    while b!=(1,0,0,1): b=q.mul(b,a,p); n+=1
    return n
for row in (q.FIRST,q.SECOND):
    p,x,z,plus,minus=row
    X,Y,Z=q.controls(p,x,z)
    T=q.period(p,x,z)
    print(p,'orders',order(X,p),order(Y,p),order(Z,p),'T',T,'powers at T',q.power(X,T,p),q.power(Y,T,p),q.power(Z,T,p))
    # all addresses of +-1
    a=b=c=(1,0,0,1); hits=[]
    for t in range(2*T):
        d=q.mul(q.mul(a,b,p),c,p)
        if d in ((1,0,0,1),(p-1,0,0,p-1)): hits.append((t,1 if d[0]==1 else -1))
        a=q.mul(a,X,p);b=q.mul(b,Y,p);c=q.mul(c,Z,p)
    print(hits)
S=[(s,k) for s in (0,1) for k in range(4)]
T=sorted((q.address(a,b),a,b) for a in S for b in S)
print(len(T),T[0],T[1],T[-1])
