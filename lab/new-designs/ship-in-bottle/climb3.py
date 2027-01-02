"""Fast search: masts may hang over bow and stern and stand in two planes, bottle has 1-2 waists."""
import sys,random,time
from climb2 import *
import climb2
def tab3(D):
    p,L,w,S,pl,B=D; n=len(p); big=S+400
    xs,wall,hit=climb2.tab(([q+200 for q in p],L,w,S+400,0,0,B)) if False else tabo(p,L,w,S,B)
    for i in range(n):
        for j in range(n):
            if pl[i]!=pl[j]: hit[i,j]=0
    return xs,wall,hit
def tabo(p,L,w,S,B,dx=4,clr=1.0):
    n=len(p); xs=np.arange(-4*round((S+max(L)+8)/4),B[3]-S+1e-6,dx); wall=np.zeros((n,len(xs),5),bool); hit=np.zeros((n,n,5,5),bool); t=np.linspace(0,1,10); arc=np.radians(np.arange(0,91,7.5)); u=np.linspace(-w,w,5)
    for i in range(n):
        l=L[i]; X=xs[:,None]+p[i]; ap=np.sin(arc)*l+w*np.cos(arc)*.8+clr
        up=(caps(B,X+u)<l+clr).any(1); fo=(caps(B,X+np.cos(arc)*l)<ap).any(1); ba=(caps(B,X-np.cos(arc)*l)<ap).any(1)
        lf=(caps(B,X+t*l)<w+clr).any(1); lb=(caps(B,X-t*l)<w+clr).any(1)
        wall[i]=np.stack([lf,fo|lf|up,up,ba|lb|up,lb],1)
    for i in range(n):
        for j in range(i+1,n):
            g=p[j]-p[i]
            for a in range(5):
                for b in range(5):
                    bad=(L[i] if a<2 else w)+(L[j] if b>2 else w)+1>g; hit[i,j,a,b]=hit[j,i,b,a]=bad
    return xs,wall,hit
def score3(D,U=None):
    p,L,w,S,pl,B=D; n=len(p)
    if p[0]<8 or p[-1]>S-8 or min(L)<22 or max(L)>62 or not 12<=B[0]<=60 or B[3]>196 or B[3]<B[0]+S or S<80 or S>124: return -9,None
    for i in range(n-1):
        if p[i+1]-p[i]<2*w+3: return -9,None
    for d in B[5]:
        if d[0]<B[0]+16 or d[0]>B[3]-14 or not 2*w<=d[2]<=B[2] or not 10<=d[1]<=34: return -9,None
    xs,wall,hit=tab3(D); U=[2]*n; fin=[k for k,x in enumerate(xs) if x>=6 and not wall[range(n),k,U].any()]
    if not fin: return -5,None
    r=solve(wall,hit,0,U,(fin[0],fin[-1]),U); return r['shortest'],(r['states'],clabel(r['route'],xs))
def des3(R,n,dims):
    S=R.randrange(80,122,4); w=R.choice([5,6]); p=sorted(R.randrange(8,S-7,2) for _ in range(n)); L=[R.randrange(22,62,2) for _ in range(n)]
    neck=R.randrange(16,56,4); end=R.randrange(min(neck+S,192),197,4); dim=[(R.randrange(neck+16,max(neck+17,end-14),4),R.randrange(10,26,4),R.randrange(w*2,40,4)) for _ in range(R.choice(dims))]
    return p,L,w,S,[R.randrange(2) for _ in p],(neck,2*w+1,max(L)+4,end,R.choice([8,14,20]),dim)
def mut3(R,D):
    p,L,w,S,pl,B=D; p,L,pl,B=p[:],L[:],pl[:],list(B); n=len(p); B[5]=list(B[5])
    for _ in range(R.choice([1,1,2,3])):
        k=R.randrange(10)
        if k<=2: p[R.randrange(n)]+=R.choice([-6,-4,-2,2,4,6])
        elif k<=5: L[R.randrange(n)]+=R.choice([-6,-4,-2,2,4,6])
        elif k==6: pl[R.randrange(n)]^=1
        elif k==7: B[0]+=R.choice([-4,4]); 
        elif k==8: q=R.choice([-4,4]); B[3]+=q; S+=R.choice([0,q])
        elif B[5]: i=R.randrange(len(B[5])); d=list(B[5][i]); j=R.randrange(3); d[j]+=R.choice([-4,4]); B[5][i]=tuple(d)
    B[2]=max(L)+4; return sorted(p),L,w,S,pl,tuple(B)
if __name__=="__main__":
    seed,n,T,dims=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),eval(sys.argv[4]); R=random.Random(seed); t0=time.time(); top={}; c=0
    while time.time()-t0<T:
        D=None
        for _ in range(150):
            E=des3(R,n,dims); s,i=score3(E); c+=1
            if D is None or s>cur: D,cur,info=E,s,i
        stall=0
        while stall<400 and time.time()-t0<T:
            E=mut3(R,D); s,i=score3(E); c+=1
            if s>=cur: stall=0 if s>cur else stall+1; D,cur,info=E,s,i
            else: stall+=1
        top[cur,str(D)]=info
    print(c,"tried", sorted((k[0] for k in top),reverse=True)[:12])
    for k in sorted(top,key=lambda k:-k[0])[:2]: print(k,top[k])
