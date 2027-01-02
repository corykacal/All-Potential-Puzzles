import numpy as np, itertools, math
from scipy.spatial import ConvexHull
def graph(P,tol=1.05):
    P=np.array(P,float); d=np.linalg.norm(P[:,None]-P[None],axis=2); m=d[d>1e-6].min()
    return P/np.linalg.norm(P,axis=1,keepdims=True),[(i,j) for i in range(len(P)) for j in range(i) if d[i,j]<m*tol]
def rot(P,pole):
    z=pole/np.linalg.norm(pole); x=np.cross(z,[0.3,.5,.8]); x/=np.linalg.norm(x); return P@np.array([x,np.cross(z,x),z]).T
g=(1+5**.5)/2
def even(v):
    a,b,c=v; return [(a,b,c),(b,c,a),(c,a,b)]
def signs(v): return {tuple(s*x for s,x in zip(ss,v)) for ss in itertools.product((1,-1),repeat=3)}
dod=set(signs((1,1,1)));[dod.update(signs(e)) for e in even((0,1/g,g))]
ti=set();[ti.update(signs(e)) for v in ((0,1,3*g),(1,2+g,2*g),(g,2,2*g+1)) for e in even(v)]
to=set();[to.update(signs(e)) for e in itertools.permutations((0,1,2))]
def faces(P,E):
    # planar faces through angular order
    n=len(P); adj={i:[] for i in range(n)}
    for i,j in E: adj[i].append(j); adj[j].append(i)
    for v in adj:
        z=P[v]; x=np.cross(z,[.3,.5,.8]); x/=np.linalg.norm(x); y=np.cross(z,x); adj[v].sort(key=lambda w:math.atan2((P[w]-z)@y,(P[w]-z)@x))
    seen=set(); F=[]
    for u in adj:
        for v in adj[u]:
            if (u,v) in seen: continue
            f=[];a,b=u,v
            while (a,b) not in seen:
                seen.add((a,b)); f.append(a); l=adj[b]; c=l[(l.index(a)-1)%len(l)]; a,b=b,c
            F.append(f)
    return F
def write(name,P,E,R,beltz):
    """belt = edges whose ends straddle or lie inside |z|<beltz on both ends"""
    with open(name,"w") as f:
        f.write(f"{len(P)} {len(E)} {R}\n"); [f.write("%.6f %.6f %.6f\n"%tuple(p)) for p in P]
        for i,j in E:
            a,b=P[i][2],P[j][2]; k=1 if max(abs(a),abs(b))<beltz else (2 if a+b>0 else 3); f.write(f"{i} {j} {k}\n")
if __name__=="__main__":
    P,E=graph(list(dod)); F=faces(P,E); c=P[F[0]].mean(0); P=rot(P,c); print("dod",len(P),len(E),sorted(set(np.round(P[:,2],3))), "edge",50*np.linalg.norm(P[E[0][0]]-P[E[0][1]])); write("dod.txt",P,E,50,.3)
    P,E=graph(list(ti)); F=faces(P,E); c=P[[f for f in F if len(f)==5][0]].mean(0); P=rot(P,c); print("ti",len(P),len(E),np.unique(np.round(P[:,2],3),return_counts=True)); write("ti.txt",P,E,50,.22)
    P,E=graph(list(to)); F=faces(P,E); c=P[[f for f in F if len(f)==6][0]].mean(0); P=rot(P,c); print("to",len(P),len(E),np.unique(np.round(P[:,2],3),return_counts=True)); write("to.txt",P,E,50,.4)
