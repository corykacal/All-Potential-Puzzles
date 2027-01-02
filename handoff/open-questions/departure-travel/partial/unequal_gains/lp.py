# Linear program for the best mixture of integer rules, for a generator given on the command line. Exploratory, floating point.
import numpy as np, itertools, sys
from scipy.optimize import linprog
def run(v,R=7,n=4001,show=True):
    v=np.array(v); D=int(v@v)
    As=[np.array(a) for a in itertools.product(range(-R,R+1),repeat=3) if np.dot(a,v)==1]
    As=sorted(As,key=lambda a:a@a)[:60]
    a0=As[0]; e1=a0-v/D; e1=e1/np.linalg.norm(e1); e2=np.cross(v/np.sqrt(D),e1)
    th=np.linspace(0,np.pi,n)[:-1]
    for it in range(4):
        U=np.outer(np.cos(th),e1)+np.outer(np.sin(th),e2)
        C=np.array([np.sqrt(1+D*(U@a)**2) for a in As]).T
        k=len(As)
        r=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[C,-np.ones(len(th))],b_ub=np.zeros(len(th)),A_eq=[np.r_[np.ones(k),0]],b_eq=[1],bounds=[(0,None)]*(k+1),method='highs')
        mu=-r.ineqlin.marginals
        s=th[mu>1e-7]; th=np.unique(np.r_[th[::1 if it==0 else 1],(s[:,None]+np.linspace(-1,1,401)*1e-3/10**(it*1.)).ravel()])
    if show:
        print('v',v,'D',D,'det',np.sqrt(D*(a0@a0)),'LP',r.fun)
        for a,p in zip(As,r.x):
            if p>1e-7: print('  a',a,p)
        for u,m in zip(U,mu) if len(mu)==len(U) else []:
            if m>1e-6: 
                # visible as x3-normalised lattice dir
                print('  dir',u/np.abs(u).max(),'mu',m)
    return r.fun
if __name__=='__main__':
    run(tuple(map(int,sys.argv[1:4])) if len(sys.argv)>3 else (2,3,4))
