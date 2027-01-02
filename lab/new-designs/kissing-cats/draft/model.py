import numpy as np, math, ctypes, random
L=ctypes.CDLL(__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"bfs.so")))
P2=ctypes.CDLL(__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"pair.so")))
# rotor order: 0 headA 1 chestA 2 baseA 3 headB 4 chestB 5 baseB. B stands at x=+D and is A-type turned by 180
D=50.0; CL=0.6
def prof(z):  # body radius of the standing cat at height z
    zz=[0,3,12,22,30,34,48,58,61]; rr=[19,21,21,19,15.5,15.5,13,11,9]
    return float(np.interp(z,zz,rr)) if z<=61 else 0
def rotpts(P,a):
    c,s=np.cos(a),np.sin(a); return np.stack([P[:,0]*c-P[:,1]*s,P[:,0]*s+P[:,1]*c,P[:,2],P[:,3]],1)
ZS=np.linspace(0,61,62); RS=np.array([prof(z) for z in ZS])
def hitsbody(P,cx):   # balls against the partner's body (stack of thin discs)
    d=np.hypot(P[:,0]-cx,P[:,1]); 
    gap=np.min(np.hypot(np.maximum(d[:,None]-RS[None],0),P[:,2][:,None]-ZS[None])*(RS[None]>0)+1e9*(RS[None]<=0),1)
    return bool((gap<P[:,3]+CL).any())
def tables(R,F=36):
    """R: six arrays of balls (x,y,z,r) in the rotor's own frame"""
    n=6; C=np.zeros((n,n,F,F),np.uint8); U=np.zeros((n,F),np.uint8); W=[]
    for i,P in enumerate(R):
        A=[rotpts(P,2*math.pi*k/F+(math.pi if i>2 else 0)) for k in range(F)]
        for k,a in enumerate(A):
            if i>2: a[:,0]+=D
            U[i,k]=hitsbody(a,D if i<3 else 0)
        W.append(np.stack(A))
    for i in range(n):
        for j in range(i+1,n):
            a=np.ascontiguousarray(W[i]); b=np.ascontiguousarray(W[j]); c=np.zeros((F,F),np.uint8); ct=np.zeros((F,F),np.uint8); v=ctypes.c_void_p
            P2.pairtab(F,a.shape[1],v(a.ctypes.data),b.shape[1],v(b.ctypes.data),ctypes.c_double(CL),v(c.ctypes.data),v(ct.ctypes.data)); C[i,j]=c; C[j,i]=ct
    return C,U
def bfs(C,U,src,N=12,F=36):
    n=6; dist=np.zeros(N**n,np.int16); hist=np.zeros(200,np.int32); far=ctypes.c_int(); E=ctypes.c_long(); src=np.array(src,np.int32)
    p=lambda a,t: a.ctypes.data_as(ctypes.POINTER(t))
    C=np.ascontiguousarray(C); U=np.ascontiguousarray(U)
    cnt=L.bfs(n,N,F//N,p(C,ctypes.c_uint8),p(U,ctypes.c_uint8),p(src,ctypes.c_int),len(src),p(dist,ctypes.c_int16),p(hist,ctypes.c_int),ctypes.byref(far),ctypes.byref(E))
    return cnt,dist,hist[:dist.max()+1],far.value,E.value
def dec(s,N=12): return tuple(int(s)//N**i%N for i in range(6))
def enc(t,N=12): return sum(int(a)%N*N**i for i,a in enumerate(t))
def legal(C,U,t,K=3):
    return not any(U[i,t[i]*K] for i in range(6)) and not any(C[i,j,t[i]*K,t[j]*K] for i in range(6) for j in range(i+1,6))
# ---- features
def tube(pts,r,n=3):
    pts=np.array(pts,float); out=[]
    for a,b in zip(pts[:-1],pts[1:]): out+= [a+(b-a)*k/n for k in range(n)]
    out.append(pts[-1]); return np.c_[np.array(out),np.full(len(out),r)]
FEET=np.array([[17.5,y,4.5,5.2] for y in(-8,8)])
def tail(s,rad,span,ztip,pw=1.4,n=10,r=4.2):
    return np.r_[FEET,tube([(-15,0,6)]+[(rad*math.cos(math.pi+s*math.radians(span)*k/n),rad*math.sin(math.pi+s*math.radians(span)*k/n),6+(ztip-6)*(k/n)**pw) for k in range(n+1)],r,2)]
def paw(phi,reach,ztip,r=4):
    c,s=math.cos(math.radians(phi)),math.sin(math.radians(phi))
    return tube([(8*c,8*s,44),(reach*.75*c,reach*.75*s,44),(reach*c,reach*s,48 if ztip>48 else ztip)]+([(reach*c,reach*s,ztip)] if ztip>48 else []),r,3)
HEAD=np.array([[3,0,74,14.8],[15,0,70,5.5],[19,0,70.6,4.3],[22.3,0,71.8,2.2]])
def halfheart(phi=0,r=2.6):
    P=[(9,0,46),(12,0,50),(12,0,56),(15,0,59.5),(20,0,59),(22.0,0,54),(17,0,53),(22.0,0,48),(17,0,48),(22.0,0,42),(18.5,0,42.5),(22.0,0,38)]
    a=np.array(P,float); c,s=math.cos(math.radians(phi)),math.sin(math.radians(phi)); return np.c_[a[:,0]*c,a[:,0]*s,a[:,2],np.full(len(a),r)]
