import sys,pickle; from ver import *; from collections import deque
def legal_set(b):
    A0,A1,B=b.A[0].astype(bool),b.A[1].astype(bool),b.B[0,1].astype(bool); return A0[:,:,None]&A1[:,None,:]&B[None]
def play(b,dep,s,D=None):
    """fewest phases, then few steps. returns list of phases, each a list of settings"""
    L=legal_set(b); D=b.D; out=[]
    while s[0]<D-1:
        k=dep[s]; best=None
        for sg in range(8):
            v=[1 if sg>>i&1 else -1 for i in range(3)]; par={s:None}; q=deque([s]); hit=None
            while q and hit is None:
                x=q.popleft()
                for mv in((1,1,1),(0,1,1),(1,0,1),(1,1,0),(1,0,0),(0,1,0),(0,0,1)):
                    y=(x[0]+v[0]*mv[0],(x[1]+v[1]*mv[1])%128,(x[2]+v[2]*mv[2])%128)
                    if not 0<=y[0]<D or y in par or not L[y]: continue
                    par[y]=x; q.append(y)
                    if (k==1 and y[0]==D-1) or (k>1 and 0<dep[y]<k): hit=y; break
            if hit:
                p=[hit]
                while par[p[-1]] is not None: p.append(par[p[-1]])
                if best is None or len(p)<len(best): best=p[::-1]
        out.append(best); s=best[-1]
    return out
def deepest(dep,k=None):
    k=k or dep.max(); z=np.argwhere(dep==k); return z
if __name__=="__main__":
    from view import draw2; import view, climb3
    r=pickle.load(open(sys.argv[1],"rb")); g=r[int(sys.argv[2])][1]; b=fine(g); k,c,f,dep=ph(b,depth=True); print(k,c[1:k+2]); z=deepest(dep,k); s=tuple(map(int,z[len(z)//2]))
    P=play(b,dep,s); st=[s]
    for p in P: a,e=p[0],p[-1]; w=lambda q:(q+64)%128-64; print(len(p),"ship",2*(e[0]-a[0]),"A",round(2.8*w(e[1]-a[1])),"B",round(2.8*w(e[2]-a[2]))); st.append(e)
    view.T=128; draw2(g,st,2.,sys.argv[3],cols=3,z=2)
