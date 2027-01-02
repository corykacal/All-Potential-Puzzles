import json, numpy as np, sys
def load(f):
    d=json.load(open(f)); return d["q"],{p["name"]:(np.array(p["v"],float),np.array(p["f"],int)) for p in d["parts"]}
def slice_(mesh,axis,c):
    v,f=mesh; s=v[:,axis]-c; o=[i for i in range(3) if i!=axis]; seg=[]
    t=s[f]; hit=(t.min(1)<0)&(t.max(1)>0)
    for tri in f[hit]:
        P=[]
        for a,b in ((0,1),(1,2),(2,0)):
            sa,sb=s[tri[a]],s[tri[b]]
            if (sa<0)!=(sb<0):
                w=sa/(sa-sb); P.append(v[tri[a]][o]*(1-w)+v[tri[b]][o]*w)
        seg.append(P)
    return np.array(seg)
def inside(seg,X,Y):  # even odd on grid rows
    a,b=seg[:,0],seg[:,1]; out=np.zeros((len(Y),len(X)),bool)
    for r,y in enumerate(Y):
        h=(a[:,1]<=y)!=(b[:,1]<=y)
        x=np.sort(a[h,0]+(y-a[h,1])*(b[h,0]-a[h,0])/(b[h,1]-a[h,1]))
        out[r]=np.searchsorted(x,X)%2==1
    return out
if __name__=="__main__":
    q,P=load("flush.json"); print({k:q[k] for k in ("Hx","Hy","Lx","Ly","zA","zB","top","S","B","W","open","grip","lift")})
    y=-q["Hy"]+5.5
    for name,x0 in (("front middle hook",0.01),("front right",q["Hx"]-6.5)):
        h=.01; Y=np.arange(y-5,y+5,h)+.003; Z=np.arange(q["zA"]-.5,q["zA"]+6,h)+.003
        T=inside(slice_(P["Tray"],0,x0),Y,Z); L=inside(slice_(P["Lid"],0,x0),Y,Z)
        print(name,"overlap now",(T&L).sum()*h*h)
        for dz in np.arange(0,1.4,.01):
            k=int(round(dz/h)); ov=(T[k:]&L[:len(Z)-k]).sum()*h*h
            if ov>.002: print("  lid first meets the hook after rising",round(dz,2)); break
    q,P=load("drawers.json"); print({k:q[k] for k in ("X","zA","zB","top","edge","groove","left","S","B","D","y0","end","clear")})
    for yy in (0.01,20.,-20.):
        h=.01; X=np.arange(-q["X"]-.5,-q["X"]+9,h)+.003; Z=np.arange(q["zB"]-.5,q["top"]+1.5,h)+.003
        T=inside(slice_(P["Cabinet"],1,yy),X,Z); L=inside(slice_(P["Lid"],1,yy),X,Z)
        print("y",yy,"overlap now",(T&L).sum()*h*h,"lid bottom over zB",Z[L.any(1)].min()-q["zB"])
        for dz in np.arange(0,1.4,.01):
            k=int(round(dz/h)); ov=(T[k:]&L[:len(Z)-k]).sum()*h*h
            if ov>.002: print("  lid first meets the leaning edge after rising",round(dz,2)); break
