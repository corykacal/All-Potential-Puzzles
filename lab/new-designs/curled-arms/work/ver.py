"""fine check of two-arm boards: 128 angles, 1 to 2 mm ship steps, several gaps; and a shortest play"""
import sys,pickle; import climb3 as c3, climb2 as c2, fast as f1
import numpy as np, math, ctypes as C; from fast import pp
LB=C.CDLL(__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"libf2b.so")))
def fine(g,ds=2.,clr=.5,step=1.6,rm=3.): return f1.Board([c3.geo(a,step) for a in g["arms"]],g["masts"],[c2.HEAD]+list(g["rocks"]),D=int(144/ds),d0=-54.,ds=ds,clr=clr,rm=rm)
def ph(b,mp=20,depth=False,maxk=40):
    cnt=np.zeros(maxk+2,"i8"); fi=np.zeros(maxk+2,"i4"); dep=np.zeros((b.D,128,128),"u1") if depth else None
    k=LB.phases2(b.D,pp(b.A[0]),pp(b.A[1]),pp(b.B[0,1]),maxk,mp,pp(cnt),pp(fi),pp(dep)); return (k,cnt,fi)+((dep,) if depth else ())
if __name__=="__main__":
    for fn in sys.argv[1:]:
        r=pickle.load(open(fn,"rb")); seen=0; last=None
        for s,g in r[:60:12]:
            o=[s[1]]
            for ds,clr in((2.,.5),(2.,.35),(2.,.8),(1.,.5)):
                k,c,f=ph(fine(g,ds,clr)); o.append((k,c[1:k+2].tolist() if clr==.5 else ""))
            print(o)
