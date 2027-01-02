"""The ship and bottle rule. x = place of the stern measured from the mouth, masts lean 0 (bow) to 180 (stern) degrees."""
import ctypes, os, math, numpy as np
H=os.path.dirname(os.path.abspath(__file__))
if not os.path.exists(H+"/tab.so"): os.system("cd %s && gcc -O3 -shared -fPIC tab.c -o tab.so -lm"%H)
_L=ctypes.CDLL(H+"/tab.so"); _v=lambda a:a.ctypes.data_as(ctypes.c_void_p)
def arr(v,t='f8'): return np.array(v,t)
class Game:
    """D = pivots p, lengths L, half widths w, planes, hull length S, bottle (neck, hn, H, end, shoulder, [(middle, half, low)...])"""
    def __init__(s,D,dx=4,T=13,clr=1.0,gap=.6,outside=None):
        p,L,w,pl,S,B=D; n=len(p); w=[w]*n if not hasattr(w,'__len__') else w; s.D,s.n,s.T,s.dx=D,n,T,dx
        k=outside or math.ceil((S+max(L)+6)/dx); s.x0=-k*dx; s.X=int((B[3]-S-s.x0)//dx)+1; s.xs=s.x0+dx*np.arange(s.X)
        s.wall=np.zeros((n,s.X,T),'u1'); s.hit=np.zeros((n,n,T,T),'u1'); q=arr([*B[:5],len(B[5]),*[v for d in B[5] for v in d]])
        s.q=q; args=[arr(p),arr(L),arr(w),arr(pl,'i4')]
        _L.tables(n,*[_v(a) for a in args],ctypes.c_double(S),_v(q),s.X,ctypes.c_double(s.x0),ctypes.c_double(dx),T,ctypes.c_double(clr),ctypes.c_double(gap),_v(s.wall),_v(s.hit)); s.U=(T-1)//2
    def whole(s):
        """Only whole swings: three rests, and a swing needs its full swept area free. Five columns so the same search runs."""
        h=s.U; W=s.wall; w=np.stack([W[:,:,0],W[:,:,:h+1].any(2),W[:,:,h],W[:,:,h:].any(2),W[:,:,-1]],2).astype('u1'); R=[[0],range(h+1),[h],range(h,s.T),[s.T-1]]
        t=np.zeros((s.n,s.n,5,5),'u1')
        for a in range(5):
            for b in range(5): t[:,:,a,b]=s.hit[:,:,R[a]][:,:,:,R[b]].any((2,3))
        g=object.__new__(Game); g.__dict__.update(s.__dict__); g.wall,g.hit,g.T,g.U=w,t,5,2; return g
    def ends(s,cork=6): return [k for k in range(s.X) if s.xs[k]>=cork and not s.wall[range(s.n),k,s.U].any()]
    def solve(s,dist=False):
        f=s.ends(); n,X,T=s.n,s.X,s.T
        if not f: return -1,[],0,None
        st=ctypes.c_int(); path=(ctypes.c_int*600)(); I=lambda v:(ctypes.c_int*len(v))(*map(int,v)); d=np.empty(X*T**n,'i4') if dist else None
        w=np.ascontiguousarray(s.wall); h=np.ascontiguousarray(s.hit)
        r=_L.bfs(n,X,T,_v(w),_v(h),0,I([s.U]*n),f[0],f[-1],I([s.U]*n),ctypes.byref(st),path,600,0,_v(d) if dist else None); out=[]
        for k in range(r+1):
            c=path[r-k]; a=[]
            for _ in range(n): a.append(c%T); c//=T
            out.append((c,*a[::-1]))
        return r,out,st.value,d
    def words(s,route):
        o=[]; A=[180*k/(s.T-1) for k in range(s.T)]
        for u,v in zip(route,route[1:]):
            for k in range(len(u)):
                if u[k]!=v[k]: o.append("ship %g>%g"%(s.xs[u[0]],s.xs[v[0]]) if k==0 else "%s%g>%g"%("abcdef"[k-1],A[u[k]],A[v[k]]))
        return o
