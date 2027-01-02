import json,math,sys,subprocess,itertools,time; import numpy as np
sys.path.insert(0,'/root/work/flatturns/lab/parts_map'); from flat_turns import clean
def sdist(poly,Z):
    v=np.array(clean(poly)); e=np.roll(v,-1,0)-v; out=np.full(len(Z),1e9); wn=np.zeros(len(Z),bool)
    for a,d in zip(v,e):
        b=a+d; w=Z-a; t=np.clip((w@d)/(d@d),0,1); out=np.minimum(out,np.hypot(*(w-t[:,None]*d).T))
        c=(a[1]>Z[:,1])!=(b[1]>Z[:,1])
        with np.errstate(all='ignore'): wn^=c&(Z[:,0]<d[0]*(Z[:,1]-a[1])/d[1]+a[0] if d[1] else False)
    return np.where(wn,-out,out)
def tables(d,h=.5,q=.08,D=36.25,R=20.0):
    """For each neighbour pair: outer[a,b] not proved closed, inner[a,b] proved open, for arcs of width h degrees about a*h, b*h (turn seen as clicks*60)."""
    N=round(360/h); M=d['layout']['moons']; names=[k for k in d['cuts']]; C=[36.25*np.array([math.cos(math.radians(60-60*i)),math.sin(math.radians(60-60*i))]) for i in range(6)]
    R=max(math.hypot(*p) for l in d['cuts'].values() for p in l[0]); m=R*math.radians(h)/2; res=[]
    for i in range(6):
        j=(i+1)%6; u=(C[j]-C[i]); D=np.hypot(*u); u/=D; n=np.array([-u[1],u[0]]); mid=(C[i]+C[j])/2
        half=math.sqrt(R*R-D*D/4)+2*q; t=R-D/2+2*q; X,Y=np.meshgrid(np.arange(-t,t+q,q),np.arange(-half,half+q,q)); Z=mid+X.reshape(-1,1)*u+Y.reshape(-1,1)*n
        S=[]
        for k in (i,j):
            A=np.empty((N,len(Z)),np.float32); W=Z-C[k]
            for a in range(N):
                s=-(math.radians(60-60*k)-math.radians(a*h)); c,z=math.cos(s),math.sin(s); A[a]=sdist(d['cuts'][names[k]][0],np.stack([c*W[:,0]-z*W[:,1],z*W[:,0]+c*W[:,1]],1))
            S.append(A)
        outer=np.empty((N,N),bool); inner=np.empty((N,N),bool); tol=1e-3
        for a in range(N):
            g=np.maximum(S[0][a],S[1]); outer[a]=~((g+m+tol).min(1)<0); inner[a]=g.min(1)>=q/math.sqrt(2)+m+tol
        res.append((outer,inner))
    return res
if __name__=='__main__':
    t=time.time(); d=json.load(open('/tmp/moon.json')); T=tables(d); print(time.time()-t); np.savez('/tmp/moonT.npz',**{'o%d'%k:x[0] for k,x in enumerate(T)},**{'i%d'%k:x[1] for k,x in enumerate(T)})
    for k,(o,i) in enumerate(T):
        print(k,o.mean(),i.mean(),(i&~o).sum()); 
        for a in range(0,720,20): print(''.join('#' if i[a,b] else '.' if not o[a,b] else '?' for b in range(0,720,10))) if k==0 else None
