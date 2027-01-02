# sample the real solids: every pair of an inner and an outer lid, one degree at a time
from geo2 import *
import sys,time
M=[int(x,16) for x in (sys.argv[1:5] if len(sys.argv)>4 else "179 18d 345 13b".split())]
def parts():
    st=lambda up:join(stud(ROW[0],-AZ),stud(ROW[0],AZ)) if up>0 else join(stud(ROW[0],-AZ),stud(ROW[0],AZ)).rotate((0,0,180))
    return st(1),st(-1),outer(M[0],M[1],-1),outer(M[2],M[3],1)
if __name__=="__main__":
    t=time.time(); u,d,L,R=parts(); nu,nl=47,51
    Ls=[ry(L,-k) for k in range(nl)]; Rs=[ry(R,k) for k in range(nl)]; Us=[rx(u,k) for k in range(nu)]; Ds=[rx(d,-k) for k in range(nu)]
    F=np.zeros((4,nu,nl),np.uint8)
    for q,(A,B) in enumerate(((Us,Ls),(Ds,Ls),(Us,Rs),(Ds,Rs))):
        for i in range(nu):
            for j in range(nl): F[q,i,j]=clash(A[i],B[j])<.3
    F.tofile("free.bin"); print("seconds",round(time.time()-t))
    for q in range(4):
        print("UL DL UR DR".split()[q])
        for i in range(0,nu,3): print("".join(".#"[1-F[q,i,j]] for j in range(nl)))
