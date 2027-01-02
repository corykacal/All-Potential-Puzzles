"""fixed-plane CEGIS: seek plane Q and P with no L3 making Q∩L3 coherent"""
from core import *
import ctypes,numpy as np
lib=ctypes.CDLL('./lib.so'); lib.setpool.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.c_void_p]
lib.anneal.argtypes=[ctypes.c_void_p]*2+[ctypes.c_int,ctypes.c_double,ctypes.c_void_p,ctypes.c_int]
n=int(sys.argv[1]);seed=int(sys.argv[2]);T=float(sys.argv[3]);its=int(sys.argv[4])
rng=random.Random(seed);lib.seedit(seed);t0=time.time();rest=0;best=0
while time.time()-t0<T:
    rest+=1
    pm=np.array(rng.sample(range(n),n),dtype=np.int32);S=np.zeros((n,n),dtype=np.int32);Pm=np.zeros((n,n),dtype=np.int32)
    for _ in range(2*n):
        i,j=sorted((rng.randrange(n),rng.randrange(n)))
        if i<j and pm[i]<pm[j]: S[i,j]=1
    pool=[]
    for it in range(400):
        keys=[[i for i in range(n)],[-i for i in range(n)],list(map(int,pm)),[-int(x) for x in pm]]+pool[-150:]
        arr=np.array(keys,dtype=np.float64); lib.setpool(n,len(keys),arr.ctypes.data)
        g=lib.anneal(pm.ctypes.data,S.ctypes.data,its,1.0,Pm.ctypes.data,0)
        if g: break
        P=[[bool(Pm[i,j]) for j in range(n)] for i in range(n)]
        fx=[list(range(n)),sorted(range(n),key=lambda i:pm[i])]
        r=solve(n,P,3,fix=fx)
        if not r:
            print('FIXFAIL',n,it,[int(x) for x in pm],[(i,j) for i in range(n) for j in range(n) if P[i][j]],'dim3',bool(solve(n,P,3,'dim')),'good2',bool(solve(n,P,2)),'good3',bool(solve(n,P,3)),flush=True);break
        k=[0]*n
        for t,i in enumerate(r[0][2]): k[i]=t
        pool.append(k)
        if time.time()-t0>T: break
    print(rest,it,round(time.time()-t0),flush=True)
