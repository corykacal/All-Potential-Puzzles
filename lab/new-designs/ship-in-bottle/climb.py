import sys,random,time
from search2 import design
from coarse import *
def score(D,n):
    p,L,w,plane,S,B=D
    if B[3]-B[0]<S+4 or any(q-r<15 for q,r in zip(p[1:],p)) or p[0]<8 or p[-1]>S-6 or max(L)>B[2]-2 or B[3]>196 or B[0]<18 or min(L)<24 : return -9,None
    for d in B[5]:
        if d[0]<B[0]+14 or d[0]>B[3]-12 or d[2]<11 or d[2]>B[2] or d[1]<9 or d[1]>40: return -9,None
    sh=Ship(p,L,w,plane,S); b=Bottle(*B); xs,wall,hit=coarse(sh,b,4,-S-68,B[3]-S); U=[2]*n
    fin=[k for k,x in enumerate(xs) if x>=10 and not wall[range(n),k,U].any()]
    if not fin or any(hit[i,j,2,2] for i in range(n) for j in range(n)): return -5,None
    r=solve(wall,hit,0,U,(fin[0],fin[-1]),U); return r['shortest'],(r['states'],clabel(r['route'],xs))
def mutate(R,D,n):
    p,L,w,plane,S,B=D; p,L,plane,B=p[:],L[:],plane[:],list(B); B[5]=[tuple(d) for d in B[5]]
    for _ in range(R.choice([1,1,2,3])):
        k=R.randrange(9)
        if k<=1: p[R.randrange(n)]+=R.choice([-6,-3,3,6])
        elif k<=3: L[R.randrange(n)]+=R.choice([-6,-3,3,6]); 
        elif k==4: i=R.randrange(n); plane[i]^=1
        elif k==5: S+=R.choice([-8,-4,4,8])
        elif k==6: B[0]+=R.choice([-8,-4,4,8])
        elif k==7: B[3]+=R.choice([-8,-4,4,8])
        elif B[5]: i=R.randrange(len(B[5])); d=list(B[5][i]); j=R.randrange(3); d[j]+=R.choice([-8,-4,4,8]); B[5][i]=tuple(d)
    B[2]=max(L)+4; return p,L,w,plane,S,tuple(B)
if __name__=="__main__":
    seed,n,T,dims=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),eval(sys.argv[4]); R=random.Random(seed); t0=time.time(); top={}
    while time.time()-t0<T:
        D=None
        for _ in range(60):
            E=design(R,n,dims); s,i=score(E,n)
            if D is None or s>cur: D,cur,info=E,s,i
        stall=0
        while stall<150 and time.time()-t0<T:
            E=mutate(R,D,n); s,i=score(E,n)
            if s>=cur: stall=0 if s>cur else stall+1; D,cur,info=E,s,i
            else: stall+=1
        top[cur,str(D)]=info
    for k in sorted(top,key=lambda k:-k[0])[:3]: print(k,top[k])
