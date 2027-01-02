import sys, math, itertools, numpy as np
sys.path.insert(0,"../../../../../lab/flush-drawers/theory"); sys.dont_write_bytecode=True
import tolerance as T
from scipy.optimize import linprog
def setup(make,size,cols,rows,c,e=0.,**st):
    q=make(*size,**{**st,"clear":c})
    Gu,Gl,bey=T.guides(q)
    Gu-=2*e;Gl-=2*e
    flush="Hx" in q
    xa=-Gu/2 if flush else q["X"]-T.guides(q)[0]; xb=xa+Gu
    X=[(j-(q["ny"]-1)/2)*q["S"] for j in cols]; Y=[(i-(q["nx"]-1)/2)*q["S"] for i in rows]
    p=c+2*e
    H=(2*q["Hx"]-12.5-q["grip"]-q["slip"]) if flush else 1
    psi=math.asin(2*(q["grip"]+2*e)/H) if flush else 0.
    P=q["pitch"]; lam=q["lane"]/2; r=q["pin"]/2; k=P-lam-q["soft"]; Q=q["soft"]+r-2*e
    ya=-Gl/2; yb=Gl/2   # lower guide, symmetric for a first look
    if not flush:
        # from front of cabinet to the back of the open drawer
        ya=q["y0"]; yb=ya+Gl
    return dict(q=q,xa=xa,xb=xb,X=X,Y=Y,p=p,psi=psi,P=P,k=k,Q=Q,ya=ya,yb=yb,run=(q["m"]-1)*P,far=max(abs(x) for x in X))
# parameters: psi, a1,b1,a2,b2, l11,l12 (lower1 ends), l21,l22, x1,x2,y1,y2
def pins(g,z):
    psi,a1,b1,a2,b2,c1,d1,c2,d2,x1,x2,y1,y2=z
    A=np.empty((2,2));B=np.empty((2,2))
    cp,sp=math.cos(psi),math.sin(psi)
    for i,(a,b,xx) in enumerate(((a1,b1,x1),(a2,b2,x2))):
        sl=(b-a)/(g["xb"]-g["xa"]); th=math.atan(sl); om=th+psi
        # line in lid frame through (0,Y+o0) 
        o0=a+(0-g["xa"])*sl
        px,py=-sp*(g["Y"][i]+o0),cp*(g["Y"][i]+o0)   # a point of the middle line
        for j,(c,d,yy) in enumerate(((c1,d1,y1),(c2,d2,y2))):
            s2=(d-c)/(g["yb"]-g["ya"]); ph=math.atan(s2)
            # lower bar: middle line x = X + c+(y-ya)*s2 ; the pin i is Y_i along the bar from its middle which is at height yy+const
            yw=yy+g["Y"][i]*math.cos(ph)+g["X"][j]*psi
            xw=g["X"][j]+c+(yw-g["ya"])*s2
            dx,dy=xw-px,yw-py
            xi=dx*math.cos(om)+dy*math.sin(om); et=-dx*math.sin(om)+dy*math.cos(om)
            A[i,j]=xi-g["X"][j]+xx; B[i,j]=et
    return A,B
def gaps(g,z,pat,stops):
    """pat=(sigma,tau); stops = lower stop index of x1,x2,y1,y2"""
    s,t=pat; S=((1,-1),(s,-s)); U=((1,t),(-1,-t)); A,B=pins(g,z); h=(g["q"]["m"]-1)/2
    out=[];ds=[]
    for i in (0,1):
        for j in (0,1):
            u=stops[i]+(0 if S[i][j]>0 else 1); v=stops[2+j]+(0 if U[i][j]>0 else 1)
            dx=S[i][j]*(A[i,j]-(u-h)*g["P"]); dy=U[i][j]*(B[i,j]-(v-h)*g["P"])
            out.append(math.hypot(max(0,dx-g["k"]),max(0,dy-g["k"]))-g["Q"]); ds.append((dx,dy))
    return np.array(out),ds
def best(g,pat,stops,fix=None,tries=3,seed=0,it=40):
    """max over states of the least gap; successive LP"""
    rng=np.random.default_rng(seed); h=(g["q"]["m"]-1)/2; P=g["P"]; p=g["p"]
    lo=np.array([-g["psi"]]+[-p]*8+[-60]*4); hi=-lo; top=(-9,None)
    for tr in range(tries):
        z=np.zeros(13)
        z[0]=rng.uniform(-1,1)*g["psi"]; z[1:9]=rng.uniform(-1,1,8)*p
        for n in range(4): z[9+n]=(stops[n]+(.5 if n or fix is None else fix)-h)*P
        rad=1.0; f=gaps(g,z,pat,stops)[0].min()
        for _ in range(it):
            J=np.empty((4,13)); g0=gaps(g,z,pat,stops)[0]
            for n in range(13):
                d=np.zeros(13); d[n]=1e-5; J[:,n]=(gaps(g,z+d,pat,stops)[0]-gaps(g,z-d,pat,stops)[0])/2e-5
            scale=np.array([.05]+[1]*12)*rad
            l=np.maximum(lo-z,-scale); u=np.minimum(hi-z,scale)
            for n in range(4):
                l[9+n]=max(-scale[9+n],(stops[n]-h)*P-z[9+n]); u[9+n]=min(scale[9+n],(stops[n]+1-h)*P-z[9+n])
            Aeq=None;beq=None
            if fix is not None: Aeq=np.zeros((1,14)); Aeq[0,9]=1; beq=[(stops[0]-h+fix)*P-z[9]]; l[9]=-9;u[9]=9
            R=linprog(np.r_[np.zeros(13),-1],A_ub=np.c_[-J,np.ones(4)],b_ub=g0,A_eq=Aeq,b_eq=beq,bounds=list(zip(l,u))+[(-9,9)])
            if R.status: break
            z2=z+R.x[:13]; f2=gaps(g,z2,pat,stops)[0].min()
            if f2>f+1e-9 or (fix is not None and _==0): z,f=z2,f2; rad=min(1,rad*1.5)
            else:
                rad/=3
                if rad<1e-5: break
        if top[1] is None or f>top[0]: top=(f,z.copy())
    return top
if __name__=="__main__":
    for make,size,cols,rows in ((T.flush,(2,2,5),(0,1),(0,1)),(T.drawers,(3,3,4),(0,1),(0,1)),(T.drawers,(3,3,4),(0,2),(0,1)),(T.drawers,(3,3,4),(0,2),(0,2)),(T.drawers,(3,3,4),(0,1),(0,2)),(T.drawers,(3,3,4),(1,2),(0,1))):
        st={k:v for k,v in T.BETTER[make].items() if k!="clear"}
        m=size[2]
        for pat in itertools.product((1,-1),repeat=2):
            for st2 in ((0,0,m-2,0),(0,0,0,0)):
                lo,hi=1,3
                for _ in range(9):
                    c=(lo+hi)/2; g=setup(make,size,cols,rows,c,**st)
                    f,z=best(g,pat,st2,fix=.5)
                    if f>=0: hi=c
                    else: lo=c
                print(make.__name__,size,cols,rows,pat,st2,"c_state %.3f"%hi, np.round(z,2),flush=True)
