# Is the crossed bar bound exact with turns? Recovered commands and output

**Unchecked.** These are the programs that were run and what they printed, copied from the run log without changes. No conclusion was recorded, and none should be read into the numbers. Run 3 edits the program of run 2. Its final form is `crossbar-second/plane.py`.

## Run 1: Print guide lengths and the present safe clearances

```bash
cd /tmp/w/repo/lab/flush-drawers/theory; python3 -B - <<'E'
import tolerance as T, math
for name,make,size in T.SIZES+[("Drawers",T.drawers,(2,3,4)),("Drawers",T.drawers,(2,2,4))]:
    q=make(*size,**T.BETTER[make]); u,l,b=T.guides(q)
    print(name,size,"S%.1f G_u %.1f G_l %.1f beyond %.1f Xs %s Ys %s run %d"%(q["S"],u,l,b,[round((j-(q['ny']-1)/2)*q['S'],1) for j in range(q['ny'])],[round((j-(q['nx']-1)/2)*q['S'],1) for j in range(q['nx'])],(q['m']-1)*9), "first",round(q['X']-u,1) if 'Hx' not in q else round(-u/2,1))
    print("   safe e=0 %.3f e=.1 %.3f e=.2 %.3f"%tuple(T.safe(make,size,e,**{k:v for k,v in T.BETTER[make].items() if k!='clear'})[1] for e in (0,.1,.2)))
E
```

Output:

```text
Flush (2, 2, 5) S60.0 G_u 145.0 G_l 119.0 beyond 0.0 Xs [-30.0, 30.0] Ys [-30.0, 30.0] run 36 first -72.5
   safe e=0 1.144 e=.1 0.926 e=.2 0.699
Flush (3, 3, 5) S60.0 G_u 205.0 G_l 179.0 beyond 0.0 Xs [-60.0, 0.0, 60.0] Ys [-60.0, 0.0, 60.0] run 36 first -102.5
   safe e=0 1.212 e=.1 0.999 e=.2 0.776
Flush (4, 4, 5) S60.0 G_u 265.0 G_l 239.0 beyond 0.0 Xs [-90.0, -30.0, 30.0, 90.0] Ys [-90.0, -30.0, 30.0, 90.0] run 36 first -132.5
   safe e=0 1.244 e=.1 1.043 e=.2 0.823
Drawers (3, 3, 4) S46.0 G_u 114.1 G_l 133.5 beyond 20.5 Xs [-46.0, 0.0, 46.0] Ys [-46.0, 0.0, 46.0] run 27 first -25.5
   safe e=0 1.666 e=.1 1.356 e=.2 1.047
Drawers (3, 3, 5) S55.0 G_u 136.6 G_l 160.5 beyond 25.0 Xs [-55.0, 0.0, 55.0] Ys [-55.0, 0.0, 55.0] run 36 first -30.0
   safe e=0 1.666 e=.1 1.357 e=.2 1.049
Drawers (4, 4, 4) S46.0 G_u 160.1 G_l 179.5 beyond 20.5 Xs [-69.0, -23.0, 23.0, 69.0] Ys [-69.0, -23.0, 23.0, 69.0] run 27 first -48.5
   safe e=0 1.792 e=.1 1.475 e=.2 1.158
Drawers (4, 4, 5) S55.0 G_u 191.6 G_l 215.5 beyond 25.0 Xs [-82.5, -27.5, 27.5, 82.5] Ys [-82.5, -27.5, 27.5, 82.5] run 36 first -57.5
   safe e=0 1.795 e=.1 1.480 e=.2 1.164
Drawers (2, 3, 4) S46.0 G_u 114.1 G_l 87.5 beyond 20.5 Xs [-46.0, 0.0, 46.0] Ys [-23.0, 23.0] run 27 first -25.5
   safe e=0 1.664 e=.1 1.354 e=.2 1.045
Drawers (2, 2, 4) S46.0 G_u 68.1 G_l 87.5 beyond 20.5 Xs [-23.0, 23.0] Ys [-23.0, 23.0] run 27 first -2.5
   safe e=0 1.431 e=.1 1.135 e=.2 0.839
```

## Run 2: Optimize the tight state of a ring in the plane

```bash
mkdir -p /tmp/w/crossbar-second && cd /tmp/w/crossbar-second && cat > plane.py <<'E'
import sys, math, itertools, numpy as np
sys.path.insert(0,"/tmp/w/repo/lab/flush-drawers/theory"); sys.dont_write_bytecode=True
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
        for n in range(4): z[9+n]=(stops[n]+.5-h)*P
        rad=1.0; f=gaps(g,z,pat,stops)[0].min()
        for _ in range(it):
            J=np.empty((4,13)); g0=gaps(g,z,pat,stops)[0]
            for n in range(13):
                d=np.zeros(13); d[n]=1e-5; J[:,n]=(gaps(g,z+d,pat,stops)[0]-gaps(g,z-d,pat,stops)[0])/2e-5
            scale=np.array([.05]+[1]*12)*rad
            l=np.maximum(lo-z,-scale); u=np.minimum(hi-z,scale)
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
                    f,z=best(g,pat,st2)
                    if f>=0: hi=c
                    else: lo=c
                print(make.__name__,size,cols,rows,pat,st2,"c_state %.3f"%hi, np.round(z,2),flush=True)
E
time python3 plane.py
```

Output:

```text
flush (2, 2, 5) (0, 1) (0, 1) (1, 1) (0, 0, 3, 0) c_state 1.004 [ 1.000e-02 -1.000e+00  1.000e+00 -1.000e+00  1.000e+00  1.000e+00
  1.000e+00 -1.000e+00 -1.000e+00 -2.889e+01  1.870e+00  2.959e+01
 -2.965e+01]
flush (2, 2, 5) (0, 1) (0, 1) (1, 1) (0, 0, 0, 0) c_state 1.004 [ 1.000e-02 -1.000e+00  1.000e+00  1.000e+00  1.000e+00  1.000e+00
  1.000e+00 -1.000e+00 -1.000e+00 -2.831e+01  1.690e+00  1.940e+00
 -2.902e+01]
flush (2, 2, 5) (0, 1) (0, 1) (1, -1) (0, 0, 3, 0) c_state 1.004 [ 1.000e-02 -1.000e+00 -1.000e+00 -1.000e+00 -1.000e+00  1.000e+00
  1.000e+00 -1.000e+00 -1.000e+00 -2.746e+01  3.100e-01  2.809e+01
  8.400e-01]
flush (2, 2, 5) (0, 1) (0, 1) (1, -1) (0, 0, 0, 0) c_state 1.004 [ 1.00e-02 -1.00e+00 -1.00e+00 -1.00e+00 -1.00e+00  1.00e+00  1.00e+00
 -1.00e+00 -1.00e+00 -2.74e+01  6.10e-01  9.80e-01  7.70e-01]
flush (2, 2, 5) (0, 1) (0, 1) (-1, 1) (0, 0, 3, 0) c_state 1.004 [-0.01 -1.   -1.    1.    1.    1.    1.    1.    1.    1.31  1.19 -1.5
  0.9 ]
flush (2, 2, 5) (0, 1) (0, 1) (-1, 1) (0, 0, 0, 0) c_state 1.004 [-1.00e-02 -1.00e+00 -1.00e+00  1.00e+00  1.00e+00  1.00e+00  1.00e+00
  1.00e+00  1.00e+00 -4.00e-02  4.70e-01 -2.75e+01  2.60e-01]
flush (2, 2, 5) (0, 1) (0, 1) (-1, -1) (0, 0, 3, 0) c_state 1.004 [-1.000e-02 -1.000e+00 -1.000e+00  1.000e+00 -1.000e+00 -1.000e+00
 -1.000e+00 -1.000e+00 -1.000e+00 -2.850e+01 -2.759e+01  2.817e+01
  1.500e+00]
flush (2, 2, 5) (0, 1) (0, 1) (-1, -1) (0, 0, 0, 0) c_state 1.004 [-1.000e-02 -1.000e+00 -1.000e+00 -0.000e+00 -1.000e+00 -1.000e+00
 -1.000e+00 -1.000e+00 -1.000e+00 -2.853e+01 -2.880e+01  1.080e+00
  2.500e+00]
drawers (3, 3, 4) (0, 1) (0, 1) (1, 1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.    -1.     1.    -1.     1.     1.    -1.    -1.     4.96
 -24.15  -4.69   5.08]
drawers (3, 3, 4) (0, 1) (0, 1) (1, 1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.    -1.     1.    -1.     1.     1.    -1.    -1.     5.11
 -23.31 -22.87   5.28]
drawers (3, 3, 4) (0, 1) (0, 1) (1, -1) (0, 0, 2, 0) c_state 1.004 [  0.     1.    -1.     1.    -1.     1.     1.    -1.    -1.     4.9
 -24.27  -5.22 -23.68]
drawers (3, 3, 4) (0, 1) (0, 1) (1, -1) (0, 0, 0, 0) c_state 1.004 [  0.     1.    -1.    -0.33  -0.34   1.     1.    -1.    -1.     4.87
 -23.64 -24.33 -23.67]
drawers (3, 3, 4) (0, 1) (0, 1) (-1, 1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.     1.    -1.    -1.    -1.    -1.    -1.   -26.54
 -23.92  23.6  -24.51]
drawers (3, 3, 4) (0, 1) (0, 1) (-1, 1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.     1.     1.     0.    -1.    -1.    -1.    -1.   -25.51
 -23.53   5.01 -23.76]
drawers (3, 3, 4) (0, 1) (0, 1) (-1, -1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.    -1.    -1.    -1.    -1.    -1.    -1.   -23.14
 -22.85  22.86   4.84]
drawers (3, 3, 4) (0, 1) (0, 1) (-1, -1) (0, 0, 0, 0) c_state 1.004 [  0.     1.    -0.16   1.    -1.     1.     1.     1.     1.     4.62
   4.83 -23.17 -23.17]
drawers (3, 3, 4) (0, 2) (0, 1) (1, 1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.    -1.     1.     1.     1.    -1.    -1.   -26.
   5.31  24.   -25.47]
drawers (3, 3, 4) (0, 2) (0, 1) (1, 1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.     1.    -1.     1.     1.     1.    -0.34  -0.34 -24.33
   5.05   4.71 -23.82]
drawers (3, 3, 4) (0, 2) (0, 1) (1, -1) (0, 0, 2, 0) c_state 1.004 [  0.     1.     1.     1.    -1.     1.     1.    -1.    -1.     5.08
 -23.52  -5.3  -23.41]
drawers (3, 3, 4) (0, 2) (0, 1) (1, -1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.     1.    -1.    -1.     1.     1.    -1.    -1.   -23.97
   5.66   5.3    6.  ]
drawers (3, 3, 4) (0, 2) (0, 1) (-1, 1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.     1.    -0.33  -1.    -1.    -1.    -1.   -25.7
 -23.73  22.62 -23.92]
drawers (3, 3, 4) (0, 2) (0, 1) (-1, 1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.     1.     1.    -0.33  -1.    -1.    -1.    -1.   -25.62
 -23.67   4.52 -23.83]
drawers (3, 3, 4) (0, 2) (0, 1) (-1, -1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.    -1.    -1.    -1.    -1.    -1.    -1.   -23.17
 -22.86  22.83   4.83]
drawers (3, 3, 4) (0, 2) (0, 1) (-1, -1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.     1.    -1.    -1.    -1.    -1.    -1.    -1.   -23.
 -22.81   4.43   4.8 ]
drawers (3, 3, 4) (0, 2) (0, 2) (1, 1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.    -1.     1.    -1.     1.    -1.     1.   -27.
   5.7   25.   -26.17]
drawers (3, 3, 4) (0, 2) (0, 2) (1, 1) (0, 0, 0, 0) c_state 1.004 [  0.     1.    -1.     1.    -1.     0.     0.     1.    -0.     5.67
 -24.   -23.26   5.75]
drawers (3, 3, 4) (0, 2) (0, 2) (1, -1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.    -1.    -1.    -1.     1.    -1.    -1.   -23.01
   4.45  22.99   4.92]
drawers (3, 3, 4) (0, 2) (0, 2) (1, -1) (0, 0, 0, 0) c_state 1.004 [  0.     1.    -1.    -0.83  -0.84   1.     1.    -1.    -1.     4.42
 -24.23 -24.83 -24.41]
drawers (3, 3, 4) (0, 2) (0, 2) (-1, 1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.     1.    -1.     1.    -1.    -1.     1.   -26.04
 -24.84  23.61 -25.29]
drawers (3, 3, 4) (0, 2) (0, 2) (-1, 1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.     1.     1.     1.     1.    -1.    -1.     1.   -24.86
 -23.82   5.   -24.03]
drawers (3, 3, 4) (0, 2) (0, 2) (-1, -1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.    -1.    -1.     1.    -1.    -1.    -1.   -23.83
 -22.74  24.     5.21]
drawers (3, 3, 4) (0, 2) (0, 2) (-1, -1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.     1.    -1.    -1.     1.    -1.    -1.    -0.12 -23.04
 -22.56   4.89   4.49]
drawers (3, 3, 4) (0, 1) (0, 2) (1, 1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.    -1.     1.    -1.     1.    -1.     1.   -26.89
   5.74  25.   -26.38]
drawers (3, 3, 4) (0, 1) (0, 2) (1, 1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.    -1.     1.    -1.     1.     1.     1.    -1.     5.37
 -23.46 -23.03   5.58]
drawers (3, 3, 4) (0, 1) (0, 2) (1, -1) (0, 0, 2, 0) c_state 1.004 [  0.     1.     0.     1.    -1.     1.    -1.    -1.    -1.     5.53
 -24.    -5.19 -23.59]
drawers (3, 3, 4) (0, 1) (0, 2) (1, -1) (0, 0, 0, 0) c_state 1.004 [  0.     1.    -1.     0.    -0.     1.     1.    -1.    -1.     5.5
 -23.63 -24.   -23.57]
drawers (3, 3, 4) (0, 1) (0, 2) (-1, 1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.     1.    -1.    -0.11  -1.    -1.    -1.   -24.86
 -23.71  23.46 -24.36]
drawers (3, 3, 4) (0, 1) (0, 2) (-1, 1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.     1.     1.    -1.     1.    -1.    -1.    -1.   -24.5
 -23.72   5.5  -24.38]
drawers (3, 3, 4) (0, 1) (0, 2) (-1, -1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.     1.    -1.    -1.     1.    -1.    -0.    -1.   -24.94
 -23.15  25.     5.6 ]
drawers (3, 3, 4) (0, 1) (0, 2) (-1, -1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.     1.    -1.    -1.     1.    -1.    -1.    -0.   -24.92
 -23.47   7.     5.66]
drawers (3, 3, 4) (1, 2) (0, 1) (1, 1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.    -1.     1.    -0.13   1.     1.    -1.    -1.     5.26
 -23.49  -5.5    5.23]
drawers (3, 3, 4) (1, 2) (0, 1) (1, 1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.    -1.     1.    -0.12   1.     1.    -1.    -1.     5.16
 -23.36 -23.38   5.12]
drawers (3, 3, 4) (1, 2) (0, 1) (1, -1) (0, 0, 2, 0) c_state 1.004 [  0.     1.    -0.44   1.     1.     1.     1.    -1.    -1.     4.92
 -24.45  -5.81 -23.9 ]
drawers (3, 3, 4) (1, 2) (0, 1) (1, -1) (0, 0, 0, 0) c_state 1.004 [  0.     1.    -0.62  -0.62   1.     1.     1.    -1.    -1.     4.67
 -23.98 -24.63 -24.03]
drawers (3, 3, 4) (1, 2) (0, 1) (-1, 1) (0, 0, 2, 0) c_state 1.004 [ 0.   -1.   -1.    1.    1.    1.    1.    1.    1.    5.    4.17 -4.5
  4.04]
drawers (3, 3, 4) (1, 2) (0, 1) (-1, 1) (0, 0, 0, 0) c_state 1.004 [  0.    -1.    -1.     1.     1.     1.     1.     1.     1.     5.
   5.67 -23.66   5.53]
drawers (3, 3, 4) (1, 2) (0, 1) (-1, -1) (0, 0, 2, 0) c_state 1.004 [  0.    -1.    -1.    -1.    -1.    -1.    -1.    -1.    -1.   -24.
 -23.74  23.63   5.63]
drawers (3, 3, 4) (1, 2) (0, 1) (-1, -1) (0, 0, 0, 0) c_state 1.004 [  0.     1.     1.     1.    -0.13   1.     1.     1.     1.     4.87
   4.68 -23.13 -23.13]

real	1m23.900s
user	0m58.372s
sys	0m0.449s
```

## Run 3: Rerun with bars kept inside their transit interval

```bash
cd /tmp/w/crossbar-second && python3 - <<'E'
s=open("plane.py").read()
s=s.replace("""            l=np.maximum(lo-z,-scale); u=np.minimum(hi-z,scale)
""","""            l=np.maximum(lo-z,-scale); u=np.minimum(hi-z,scale)
            for n in range(4):
                l[9+n]=max(-scale[9+n],(stops[n]-h)*P-z[9+n]); u[9+n]=min(scale[9+n],(stops[n]+1-h)*P-z[9+n])
""")
s=s.replace("l[9]=-9;u[9]=9","l[9]=-9;u[9]=9").replace("f,z=best(g,pat,st2)","f,z=best(g,pat,st2,fix=.5)")
s=s.replace("z[9+n]=(stops[n]+.5-h)*P","z[9+n]=(stops[n]+(.5 if n or fix is None else fix)-h)*P")
open("plane.py","w").write(s)
E
time python3 plane.py
```

Output:

```text
flush (2, 2, 5) (0, 1) (0, 1) (1, 1) (0, 0, 3, 0) c_state 2.113 [  0.03  -2.11  -2.11   2.11   2.11   2.11   2.11  -2.11  -2.11 -13.5
 -13.24  18.   -14.71]
flush (2, 2, 5) (0, 1) (0, 1) (1, 1) (0, 0, 0, 0) c_state 1.980 [ -0.03   1.98  -1.98  -1.9    1.98   1.98   1.98  -1.98  -1.98 -13.5
 -14.48 -18.    -9.  ]
flush (2, 2, 5) (0, 1) (0, 1) (1, -1) (0, 0, 3, 0) c_state 2.137 [  0.03  -2.14   2.14  -2.14  -2.14   2.14   2.14  -2.14  -2.14 -13.5
 -13.28  18.   -12.41]
flush (2, 2, 5) (0, 1) (0, 1) (1, -1) (0, 0, 0, 0) c_state 2.156 [  0.03  -2.15   2.15  -2.15  -2.15   2.15   2.15  -2.15  -2.15 -13.5
 -12.51  -9.   -12.12]
flush (2, 2, 5) (0, 1) (0, 1) (-1, 1) (0, 0, 3, 0) c_state 2.648 [ -0.04  -2.64  -2.64   2.64   2.64  -2.64  -2.64   2.64   2.64 -13.5
 -12.3   14.73 -12.48]
flush (2, 2, 5) (0, 1) (0, 1) (-1, 1) (0, 0, 0, 0) c_state 1.980 [ -0.03   1.98  -1.98   1.98  -1.98   1.98   1.98   1.98   1.98 -13.5
  -9.08 -18.    -9.  ]
flush (2, 2, 5) (0, 1) (0, 1) (-1, -1) (0, 0, 3, 0) c_state 2.164 [  0.03  -2.16   2.16  -2.16  -2.16  -2.16  -2.16  -2.16  -2.16 -13.5
 -18.    16.54 -11.92]
flush (2, 2, 5) (0, 1) (0, 1) (-1, -1) (0, 0, 0, 0) c_state 2.164 [  0.03  -2.16   2.16  -2.16  -2.16  -1.84  -2.16  -2.16  -2.16 -13.5
 -18.    -9.   -11.92]
drawers (3, 3, 4) (0, 1) (0, 1) (1, 1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -2.21  -2.21  -9.
 -13.5    8.24  -4.5 ]
drawers (3, 3, 4) (0, 1) (0, 1) (1, 1) (0, 0, 0, 0) c_state 2.605 [ 0.   -2.61 -2.61  2.61  2.61  2.61  2.61 -2.61 -2.61 -9.   -7.9  -4.5
 -9.46]
drawers (3, 3, 4) (0, 1) (0, 1) (1, -1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -2.21  -2.21  -9.
 -13.5    8.24 -13.5 ]
drawers (3, 3, 4) (0, 1) (0, 1) (1, -1) (0, 0, 0, 0) c_state 2.641 [ 0.    2.42  2.64 -2.64 -2.64  2.64  2.64 -2.64 -2.64 -9.   -7.94 -4.5
 -8.62]
drawers (3, 3, 4) (0, 1) (0, 1) (-1, 1) (0, 0, 2, 0) c_state 2.215 [ 0.   -2.21  2.21  2.21 -2.21  2.21  2.21  0.21  0.18 -9.   -4.5   8.24
 -4.5 ]
drawers (3, 3, 4) (0, 1) (0, 1) (-1, 1) (0, 0, 0, 0) c_state 2.484 [ 0.   -2.48  2.48  2.48 -2.48 -2.48 -2.48  2.48  2.48 -9.   -8.1  -8.79
 -6.59]
drawers (3, 3, 4) (0, 1) (0, 1) (-1, -1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -2.21   2.18  -9.
  -4.5    8.24 -13.5 ]
drawers (3, 3, 4) (0, 1) (0, 1) (-1, -1) (0, 0, 0, 0) c_state 2.945 [  0.     2.94  -2.94   2.94  -2.94   2.94   2.94   2.94  -2.76  -9.
  -4.5  -13.5  -13.5 ]
drawers (3, 3, 4) (0, 2) (0, 1) (1, 1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -2.21  -2.21  -9.
 -13.5    8.24  -4.5 ]
drawers (3, 3, 4) (0, 2) (0, 1) (1, 1) (0, 0, 0, 0) c_state 2.605 [ 0.   -2.61 -2.61  2.61  2.61  2.61  2.61 -2.61 -2.61 -9.   -7.9  -4.5
 -9.46]
drawers (3, 3, 4) (0, 2) (0, 1) (1, -1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -1.79  -1.47  -9.
 -13.5    8.24 -13.5 ]
drawers (3, 3, 4) (0, 2) (0, 1) (1, -1) (0, 0, 0, 0) c_state 2.621 [ 0.    2.39  2.62 -2.62 -2.62  2.62  2.62 -2.62 -2.62 -9.   -7.92 -4.5
 -8.57]
drawers (3, 3, 4) (0, 2) (0, 1) (-1, 1) (0, 0, 2, 0) c_state 2.215 [ 0.   -2.21  2.21  2.21 -2.21  2.21  2.21  0.21  0.18 -9.   -4.5   8.24
 -4.5 ]
drawers (3, 3, 4) (0, 2) (0, 1) (-1, 1) (0, 0, 0, 0) c_state 2.801 [ 0.  -2.8 -2.8  2.8  2.8 -2.8 -2.8  2.8  2.8 -9.  -9.  -8.1 -8.1]
drawers (3, 3, 4) (0, 2) (0, 1) (-1, -1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21   2.21   2.21  -9.
  -4.5    8.24 -13.5 ]
drawers (3, 3, 4) (0, 2) (0, 1) (-1, -1) (0, 0, 0, 0) c_state 2.945 [  0.     1.16   2.94  -2.94  -2.94  -2.94  -2.94  -2.94  -2.94  -9.
 -13.5   -4.5   -8.24]
drawers (3, 3, 4) (0, 2) (0, 2) (1, 1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -0.79  -2.21  -9.
 -13.5    8.24  -4.5 ]
drawers (3, 3, 4) (0, 2) (0, 2) (1, 1) (0, 0, 0, 0) c_state 2.801 [ 0.  -2.8 -2.8  2.8  2.8  2.8  2.8 -2.8 -2.8 -9.  -4.5 -4.5 -9.9]
drawers (3, 3, 4) (0, 2) (0, 2) (1, -1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -2.21  -2.21  -9.
 -13.5    8.24 -13.  ]
drawers (3, 3, 4) (0, 2) (0, 2) (1, -1) (0, 0, 0, 0) c_state 2.684 [ 0.    1.13  2.68 -2.68 -2.68 -2.68  2.68 -2.68 -2.68 -9.   -8.13 -4.5
 -8.82]
drawers (3, 3, 4) (0, 2) (0, 2) (-1, 1) (0, 0, 2, 0) c_state 2.215 [ 0.   -2.21  2.21  2.21 -2.21  2.21  2.21 -2.21  0.18 -9.   -4.5   8.24
 -4.5 ]
drawers (3, 3, 4) (0, 2) (0, 2) (-1, 1) (0, 0, 0, 0) c_state 2.668 [ 0.   -2.67 -2.67  2.67  2.67  2.67 -2.67 -2.67  2.67 -9.   -9.   -8.37
 -8.37]
drawers (3, 3, 4) (0, 2) (0, 2) (-1, -1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -0.21   0.83  -9.
  -4.5    8.24 -13.5 ]
drawers (3, 3, 4) (0, 2) (0, 2) (-1, -1) (0, 0, 0, 0) c_state 2.914 [ 0.000e+00  2.910e+00 -2.910e+00  6.700e-01 -2.910e+00  2.910e+00
  2.910e+00 -1.910e+00 -1.000e-02 -9.000e+00 -4.500e+00 -1.350e+01
 -1.347e+01]
drawers (3, 3, 4) (0, 1) (0, 2) (1, 1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21   2.21  -2.21  -9.
 -13.5    8.24  -4.5 ]
drawers (3, 3, 4) (0, 1) (0, 2) (1, 1) (0, 0, 0, 0) c_state 2.586 [ 0.   -2.58 -2.58  2.58  2.58 -2.58  2.58 -2.58 -2.58 -9.   -8.02 -4.5
 -9.42]
drawers (3, 3, 4) (0, 1) (0, 2) (1, -1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -2.21  -2.21  -9.
 -13.5    8.24 -13.5 ]
drawers (3, 3, 4) (0, 1) (0, 2) (1, -1) (0, 0, 0, 0) c_state 2.824 [ 0.    1.15  2.82 -2.82 -2.82 -2.82  2.82 -2.82 -2.82 -9.   -8.27 -4.5
 -9.18]
drawers (3, 3, 4) (0, 1) (0, 2) (-1, 1) (0, 0, 2, 0) c_state 2.215 [ 0.   -2.21  2.21  2.21 -2.21  2.21  2.21 -2.21  0.18 -9.   -4.5   8.24
 -5.  ]
drawers (3, 3, 4) (0, 1) (0, 2) (-1, 1) (0, 0, 0, 0) c_state 2.434 [ 0.   -2.43  2.43  2.43 -2.43  2.43 -2.43 -2.43  2.43 -9.   -8.11 -8.86
 -7.14]
drawers (3, 3, 4) (0, 1) (0, 2) (-1, -1) (0, 0, 2, 0) c_state 2.215 [  0.    -2.21   2.21   2.21  -2.21   2.21   2.21  -2.21   0.18  -9.
  -4.5    8.24 -13.5 ]
drawers (3, 3, 4) (0, 1) (0, 2) (-1, -1) (0, 0, 0, 0) c_state 2.945 [  0.     2.94  -2.94   2.94  -2.94   2.94   2.94   2.94   2.94  -9.
  -4.5  -13.5  -13.5 ]
drawers (3, 3, 4) (1, 2) (0, 1) (1, 1) (0, 0, 2, 0) c_state 2.605 [ 0.   -2.61 -2.61  2.61  2.61  2.61  2.61 -2.61 -2.61 -9.   -7.9  13.5
 -9.46]
drawers (3, 3, 4) (1, 2) (0, 1) (1, 1) (0, 0, 0, 0) c_state 2.605 [ 0.   -2.61 -2.61  2.61  2.61  2.61  2.61 -2.61 -2.61 -9.   -7.9  -4.5
 -9.46]
drawers (3, 3, 4) (1, 2) (0, 1) (1, -1) (0, 0, 2, 0) c_state 2.820 [ 0.    2.6   2.82 -2.82 -2.82  2.82  2.82 -2.82 -2.82 -9.   -4.5  13.5
 -8.12]
drawers (3, 3, 4) (1, 2) (0, 1) (1, -1) (0, 0, 0, 0) c_state 2.629 [ 0.    2.27  2.63 -2.63 -2.63  2.63  2.63 -2.63 -2.63 -9.   -7.93 -4.5
 -8.59]
drawers (3, 3, 4) (1, 2) (0, 1) (-1, 1) (0, 0, 2, 0) c_state 2.801 [ 0.  -2.8 -2.8  2.8  2.8 -2.8 -2.8  2.8  2.8 -9.  -9.   9.9 -8.1]
drawers (3, 3, 4) (1, 2) (0, 1) (-1, 1) (0, 0, 0, 0) c_state 2.801 [ 0.  -2.8 -2.8  2.8  2.8 -2.8 -2.8  2.8  2.8 -9.  -9.  -8.1 -8.1]
drawers (3, 3, 4) (1, 2) (0, 1) (-1, -1) (0, 0, 2, 0) c_state 2.906 [  0.    -2.9    0.35   2.9    2.9    2.9    2.9    2.9    2.9   -9.
  -4.5    8.21 -13.5 ]
drawers (3, 3, 4) (1, 2) (0, 1) (-1, -1) (0, 0, 0, 0) c_state 3.000 [  0.     0.28   3.    -3.    -3.    -3.    -3.    -3.    -3.    -9.
 -13.5   -4.5   -8.31]

real	0m58.561s
user	0m39.190s
sys	0m0.278s
```

## Web searches

- planar mechanism joint clearance loose sliders motion passes forbidden position exact clearance bound rotation configuration space connectivity
- 2-SAT solution graph connectivity disconnected strongly connected component implication graph cycle boolean connectivity theorem Schwerdtfeger Gopalan
- interlocking sliders puzzle tolerance "clearance" simultaneous motion cheat burr puzzle loose fit shortcut rotation proof no rotational solution

Only the result lists were seen. No paper was opened.
