"""Ships with a high stern and bow: a lowered mast has to lie between them."""
import sys,random,time
from model import *
from coarse import clabel,NM
import math
# fast analytic model. mast i: pivot p, length L, half width w. one plane. five poses as in coarse.py
def caps(B,X): return Bottle(*B).cap(X)
def tab(D,dx=4,clr=1.0):
    p,L,w,S,cs,cb,B=D; n=len(p); x0=-S-68 if False else -S-max(L)-6; xs=np.arange(-4*round(-x0/4),B[3]-S+1e-6,dx); wall=np.zeros((n,len(xs),5),bool); hit=np.zeros((n,n,5,5),bool); t=np.linspace(0,1,14)
    for i in range(n):
        l=L[i]; X=xs[:,None]+p[i]
        u=np.linspace(-w,w,5); up=(caps(B,X+u)<l+clr).any(1)
        arc=np.radians(np.arange(0,91,7.5)); fo=(caps(B,X+np.cos(arc)*l)<np.sin(arc)*l+w*np.cos(arc)*.8+clr).any(1); ba=(caps(B,X-np.cos(arc)*l)<np.sin(arc)*l+w*np.cos(arc)*.8+clr).any(1)
        lf=(caps(B,X+t*l)<w+clr).any(1); lb=(caps(B,X-t*l)<w+clr).any(1)
        f_ok=p[i]+l<=S-cb; b_ok=p[i]-l>=cs
        wall[i]=np.stack([lf|(not f_ok),fo|lf|up|(not f_ok),up,ba|lb|up|(not b_ok),lb|(not b_ok)],1)
    for i in range(n):
        for j in range(i+1,n):                       # j stands nearer the bow
            g=p[j]-p[i]
            # i leaning or lying forward reaches p_i+L_i, j back reaches p_j-L_j. up takes half width w
            def reach(a,l): return l if a in(0,1) else w if a==2 else w    # toward the bow
            def reachb(a,l): return l if a in(3,4) else w
            for a in range(5):
                for b in range(5):
                    ra,rb=reach(a,L[i]),reachb(b,L[j]); ok=ra+rb+1<=g
                    hit[i,j,a,b]=hit[j,i,b,a]=not ok
    return xs,wall,hit
def design(R,n,dims):
    S=R.choice(range(84,121,4)); cs=R.randrange(6,22,3); cb=R.randrange(4,18,3); w=R.choice([5,6]); inner=S-cs-cb
    p=sorted(R.randrange(cs+6,S-cb-5,2) for _ in range(n)); L=[R.randrange(20,62,2) for _ in range(n)]
    dim=[]; neck=R.randrange(12,50,4); end=R.randrange(neck+S,198,4) if neck+S<194 else 194
    for _ in range(R.choice(dims)): dim.append((R.randrange(neck+12,end-10,4),R.randrange(10,26,4),R.randrange(w*2,max(L)-4,4)))
    return p,L,w,S,cs,cb,(neck,2*w+1,max(L)+3,end,R.choice([6,10,16]),dim)
def score(D):
    p,L,w,S,cs,cb,B=D; n=len(p)
    if any(q-r<2*w+2 for q,r in zip(p[1:],p)) or p[0]<cs+w or p[-1]>S-cb-w or min(L)<20 or max(L)>64 or not 10<=B[0]<=60 or B[3]>198 or B[3]<B[0]+S-10 or cs<4 or cb<4: return -9,None
    for d in B[5]:
        if d[0]<B[0]+12 or d[0]>B[3]-10 or not 2*w<=d[2]<=B[2] or not 9<=d[1]<=40: return -9,None
    xs,wall,hit=tab(D); U=[2]*n; fin=[k for k,x in enumerate(xs) if x>=8 and not wall[range(n),k,U].any()]
    if not fin or wall[range(n),0,U].any(): return -5,None
    r=solve(wall,hit,0,U,(fin[0],fin[-1]),U); return r['shortest'],(r['states'],clabel(r['route'],xs))
def mutate(R,D):
    p,L,w,S,cs,cb,B=D; p,L,B=p[:],L[:],list(B); n=len(p); B[5]=list(B[5])
    for _ in range(R.choice([1,1,2,3])):
        k=R.randrange(10)
        if k<=2: p[R.randrange(n)]+=R.choice([-4,-2,2,4])
        elif k<=5: L[R.randrange(n)]+=R.choice([-4,-2,2,4])
        elif k==6: S+=R.choice([-4,4]); 
        elif k==7: B[0]+=R.choice([-4,4])
        elif k==8: B[3]+=R.choice([-8,-4,4,8])
        elif B[5]: i=R.randrange(len(B[5])); d=list(B[5][i]); j=R.randrange(3); d[j]+=R.choice([-4,4]); B[5][i]=tuple(d)
        else: cs+=R.choice([-3,3])
    B[2]=max(L)+3; return sorted(p),L,w,S,cs,cb,tuple(B)
if __name__=="__main__":
    seed,n,T,dims=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),eval(sys.argv[4]); R=random.Random(seed); t0=time.time(); top={}; c=0
    while time.time()-t0<T:
        D=None
        for _ in range(200):
            E=design(R,n,dims); s,i=score(E); c+=1
            if D is None or s>cur: D,cur,info=E,s,i
        stall=0
        while stall<300 and time.time()-t0<T:
            E=mutate(R,D); s,i=score(E); c+=1
            if s>=cur: stall=0 if s>cur else stall+1; D,cur,info=E,s,i
            else: stall+=1
        top[cur,str(D)]=info
    print(c,"tried", sorted((k[0] for k in top),reverse=True)[:12])
    for k in sorted(top,key=lambda k:-k[0])[:2]: print(k,top[k])
