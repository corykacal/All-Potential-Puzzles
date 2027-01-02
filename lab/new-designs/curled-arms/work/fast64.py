from eng import curl_pts, discs
import ctypes as C, numpy as np, math, time
Lf=C.CDLL(__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"libfast64.so"))); T=64; F=np.float32; fl=C.c_float
pp=lambda a:a.ctypes.data_as(C.c_void_p) if a is not None else None
class Board:
    def __init__(s,arms,masts,rocks=(),D=72,d0=-62.,ds=2.,rm=3.,clr=.5,post=5.5):
        """arms: (x,y,discs)"""
        s.__dict__.update(arms=list(arms),masts=np.array(masts,F),rocks=list(rocks),D=D,d0=d0,ds=ds,rm=rm,clr=clr,post=post); s.N=len(arms); s.A=[None]*s.N; s.B={}
        for i in range(s.N): s.ship(i)
        for i in range(s.N):
            for j in range(i+1,s.N): s.pair(i,j)
    def ship(s,i):
        x,y,q=s.arms[i]; q=np.ascontiguousarray(q,F); st=np.array([(a[0],a[1],s.post) for j,a in enumerate(s.arms) if j!=i]+s.rocks,F).reshape(-1,3); A=np.zeros((s.D,T),"u1")
        st=np.ascontiguousarray(st); Lf.ship_table(fl(x),fl(y),len(q),pp(q),s.D,fl(s.d0),fl(s.ds),fl(s.rm),fl(s.clr),len(s.masts),pp(s.masts),len(st),pp(st),pp(A)); s.A[i]=A
    def pair(s,i,j):
        a,b=s.arms[i],s.arms[j]; B=np.zeros((T,T),"u1"); p,q=np.ascontiguousarray(a[2],F),np.ascontiguousarray(b[2],F)
        Lf.pair_table(pp(np.array(a[:2],F)),len(p),pp(p),pp(np.array(b[:2],F)),len(q),pp(q),fl(s.clr),pp(B)); s.B[i,j]=B
    def layers(s,maxk=60,minpop=200,depth=False):
        cnt=np.zeros(maxk+2,"i8"); fi=np.zeros(maxk+2,"i4"); dep=np.zeros((s.D,T,T,T),"u1") if depth else None
        k=Lf.layers(s.D,pp(s.A[0]),pp(s.A[1]),pp(s.A[2]),pp(s.B[0,1]),pp(s.B[0,2]),pp(s.B[1,2]),maxk,minpop,pp(cnt),pp(fi),pp(dep)); return (k,cnt,fi)+((dep,) if depth else ())

    def hands(s,maxk=60,minpop=200,depth=False):
        cnt=np.zeros(maxk+2,"i8"); fi=np.zeros(maxk+2,"i4"); dep=np.zeros((s.D,T,T,T),"u1") if depth else None
        k=Lf.hands(s.D,pp(s.A[0]),pp(s.A[1]),pp(s.A[2]),pp(s.B[0,1]),pp(s.B[0,2]),pp(s.B[1,2]),maxk,minpop,pp(cnt),pp(fi),pp(dep)); return (k,cnt,fi)+((dep,) if depth else ())

    def phases(s,maxk=40,minpop=200,depth=False):
        cnt=np.zeros(maxk+2,"i8"); fi=np.zeros(maxk+2,"i4"); dep=np.zeros((s.D,T,T,T),"u1") if depth else None
        k=Lf.phases(s.D,pp(s.A[0]),pp(s.A[1]),pp(s.A[2]),pp(s.B[0,1]),pp(s.B[0,2]),pp(s.B[1,2]),maxk,minpop,pp(cnt),pp(fi),pp(dep)); return (k,cnt,fi)+((dep,) if depth else ())
