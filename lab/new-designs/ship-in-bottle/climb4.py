import sys,random,time
from ship import *
def des(R,n,dims):
    S=R.randrange(84,126,4); w=R.choice(WS); p=sorted(R.randrange(10,S-9,2) for _ in range(n)); L=[R.randrange(24,62,2) for _ in range(n)]
    neck=R.randrange(16,48,4); end=R.randrange(min(neck+S,192),197,4)
    return p,L,w,[R.randrange(2) for _ in p],S,(neck,w+2,max(L)+4,end,R.choice([8,14,20]),[(R.randrange(neck+16,max(neck+17,end-14),4),R.randrange(10,26,4),R.randrange(w*2,44,4)) for _ in range(R.choice(dims))])
def mut(R,D):
    p,L,w,pl,S,B=D; p,L,pl,B=p[:],L[:],pl[:],list(B); n=len(p); B[5]=list(B[5])
    for _ in range(R.choice([1,1,2,3])):
        k=R.randrange(10)
        if k<=2: p[R.randrange(n)]+=R.choice([-6,-4,-2,2,4,6])
        elif k<=5: L[R.randrange(n)]+=R.choice([-6,-4,-2,2,4,6])
        elif k==6: pl[R.randrange(n)]^=1
        elif k==7: B[0]+=R.choice([-4,4])
        elif k==8: q=R.choice([-4,4]); B[3]+=q; S+=R.choice([0,q])
        elif B[5]: i=R.randrange(len(B[5])); d=list(B[5][i]); j=R.randrange(3); d[j]+=R.choice([-4,4]); B[5][i]=tuple(d)
    B[2]=max(L)+4; return sorted(p),L,w,pl,S,tuple(B)
def score(D,T=13):
    p,L,w,pl,S,B=D; n=len(p)
    if p[0]<w+3 or p[-1]>S-w-2 or min(L)<24 or max(L)>62 or not 12<=B[0]<=56 or not B[0]+S<=B[3]<=196 or S<80: return -9,None
    for i in range(n-1):
        if p[i+1]-p[i]<2*w+2: return -9,None
    for d in B[5]:
        if d[0]<B[0]+16 or d[0]>B[3]-14 or not w+6<=d[2]<=B[2] or not 10<=d[1]<=34: return -9,None
    g=Game(D); g2=g.whole(); r2=g2.solve()
    if r2[0]<10: return r2[0]/2,None
    if r2[0]<=CUR[0]*.9: return r2[0]/2,None
    if n>3: g=Game(D,T=9)
    r=g.solve(); return min(r[0],20)+.1*min(r[0],r2[0]) if r[0]>0 else r2[0]/2,(r[0],r2[0],r[2],g.words(r[1]),g2.words(r2[1]))
CUR=[0]
if __name__=="__main__":
    seed,n,TT,dims,WS=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),eval(sys.argv[4]),eval(sys.argv[5]); R=random.Random(seed); t0=time.time(); top={}; c=0
    while time.time()-t0<TT:
        D=None; CUR[0]=0
        for _ in range(200):
            E=des(R,n,dims); s,i=score(E); c+=1
            if D is None or s>cur: D,cur,info=E,s,i
        stall=0
        while stall<500 and time.time()-t0<TT:
            E=mut(R,D); CUR[0]=info[1] if info else 0; s,i=score(E); c+=1
            if s>=cur: stall=0 if s>cur else stall+1; D,cur,info=E,s,i
            else: stall+=1
        top[cur,str(D)]=info
    print(c,"tried", sorted((round(k[0],1) for k in top),reverse=True)[:12])
    for k in sorted(top,key=lambda k:-k[0])[:2]: print(k,top[k])
