import math
pi=math.pi;deg=math.degrees;rad=math.radians
def cands(L1,L2):pass
def E(k,A,B,N=None):
    """two unit discs, axles k apart; A, B offsets (ccw) of the bites of disc 1, 2 from facing.
    least clearance e for which the position is free: max over lens of min distance to bite centres, minus 1"""
    C=[(k*math.cos(a),k*math.sin(a)) for a in A]+[(k-k*math.cos(b),-k*math.sin(b)) for b in B]
    h=math.sqrt(1-k*k/4); P=[(k/2,h),(k/2,-h)]
    inl=lambda p:p[0]**2+p[1]**2<=1+1e-12 and (p[0]-k)**2+p[1]**2<=1+1e-12
    n=len(C)
    def circ_line(o,u,v,w): # points on unit circle about o with u x+v y=w
        d=w-u*o[0]-v*o[1]; q=u*u+v*v
        if q<1e-18: return
        t=1-d*d/q
        if t<0: return
        t=math.sqrt(t/q)
        for s in(1,-1): yield(o[0]+u*d/q-s*v*t,o[1]+v*d/q+s*u*t)
    for i in range(n):
        for o in((0,0),(k,0)):
            x,y=o[0]-C[i][0],o[1]-C[i][1];l=math.hypot(x,y)
            if l>1e-12: P.append((o[0]+x/l,o[1]+y/l))
        for j in range(i):
            u,v=2*(C[i][0]-C[j][0]),2*(C[i][1]-C[j][1]); w=C[i][0]**2+C[i][1]**2-C[j][0]**2-C[j][1]**2
            for o in((0,0),(k,0)): P+=circ_line(o,u,v,w)
            for l in range(j):
                u2,v2=2*(C[i][0]-C[l][0]),2*(C[i][1]-C[l][1]); w2=C[i][0]**2+C[i][1]**2-C[l][0]**2-C[l][1]**2
                d=u*v2-v*u2
                if abs(d)>1e-15: P.append(((w*v2-v*w2)/d,(u*w2-w*u2)/d))
    return max(min(math.hypot(p[0]-c[0],p[1]-c[1]) for c in C) for p in P if inl(p))-1
def brute(k,A,B,n=400):
    C=[(k*math.cos(a),k*math.sin(a)) for a in A]+[(k-k*math.cos(b),-k*math.sin(b)) for b in B]
    h=math.sqrt(1-k*k/4);w=1-k/2;best=-9
    for i in range(n+1):
        for j in range(n+1):
            p=(k/2-w+2*w*i/n,-h+2*h*j/n)
            if p[0]**2+p[1]**2<=1 and (p[0]-k)**2+p[1]**2<=1: best=max(best,min(math.hypot(p[0]-c[0],p[1]-c[1]) for c in C))
    return best-1
def ringe(k,s,n=2000):
    return max((E(k,[s*i/n],[s-s*i/n]),s*i/n) for i in range(n+1))
if __name__=="__main__":
    import random
    for _ in range(12):
        k=random.uniform(1.2,1.95);A=[random.uniform(-2,2) for _ in range(random.randint(1,2))];B=[random.uniform(-2,2) for _ in range(random.randint(1,2))]
        print(round(E(k,A,B),4),round(brute(k,A,B),4))
    for N in(5,6,8,10,12,16,18,24):
        s=2*pi/N;row=[]
        for k in(1.16,1.2,1.3,1.42,1.5,1.6,1.7,1.8,1.8125,1.9,1.95):
            e,x=ringe(k,s,400); slot=math.sqrt(1+4*k*(k-1)*math.sin(s/4)**2)-1
            row.append("%.4f@%.0f/%.4f"%(e,deg(x),slot))
        print(N,*row)
