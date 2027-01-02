# Stopper: blocks of 16 mm cubes in a lane with 0.35 mm of air on both sides, pushed by one finger on one cube. Sizes from stopper-mesh.js.
import sys,time,re,itertools
from lib import *
t0=time.time(); P=16; e=.175
def shapes():
    s=open(__import__('os').path.join(sys.path[0],'../stopper/stopper.js')).read(); found={}
    for t in set(re.findall(r'"([.A-F]{27,36}|[.A-F/ |]{27,60})"',s)):
        q=re.sub(r'[^.A-F]','',t)
        if len(q)<27: continue
        for k in sorted(set(q)-{'.'}):
            c=[(i%3,i//3%3,i//9) for i,ch in enumerate(q) if ch==k]
            found[canon(c)]=found.get(canon(c),0)+1
    return found
def rots():
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1,-1),repeat=3):
            M=np.zeros((3,3),int)
            for i in range(3): M[i,p[i]]=s[i]
            if round(np.linalg.det(M))==1: yield M
ROT=list(rots())
def norm(c): c=np.array(c); c=c-c.min(0); return tuple(sorted(map(tuple,c.tolist())))
def canon(c): return min(norm(np.array(c)@M.T) for M in ROT)
def scene(cells,dt=8e-5):
    """Lane along x: walls at both sides in y, floor and ceiling in z, all 0.35 mm from the block (the tightest place it can be in)."""
    C=np.array(cells); n=C.max(0)+1; inner=''.join(box(x*P+e,(x+1)*P-e,y*P+e,(y+1)*P-e,z*P+e,(z+1)*P-e) for x,y,z in cells)
    # bridges between neighbours so that the block is one piece with straight sides
    for (x,y,z) in cells:
        for d in range(3):
            q=[x,y,z]; q[d]+=1
            if tuple(q) in set(map(tuple,cells)):
                lo=[x*P+e,y*P+e,z*P+e]; hi=[(x+1)*P-e,(y+1)*P-e,(z+1)*P-e]; lo[d]=(q[d])*P-e-.1; hi[d]=q[d]*P+e+.1; inner+=box(lo[0],hi[0],lo[1],hi[1],lo[2],hi[2])
    Yw,Zw=n[1]*P+e,n[2]*P+e
    w=box(-90,190,Yw,Yw+10,-30,90)+box(-90,190,-e-10,-e,-30,90)+box(-90,190,-40,100,-e-10,-e)+box(-90,190,-40,100,Zw,Zw+10)
    return build(w,free("b",inner),dt=dt)
def test(cells,cube,mu,F=10,T=.14,dy=0,dz=0,sc=None):
    m,d=sc or scene(cells); x,y,z=cube; p=Push(m,d,"b",(x*P+e,(y+.5)*P+dy,(z+.5)*P+dz),(1,0,0),fmax=F)
    setmu(m,mu); mujoco.mj_resetData(m,d); mujoco.mj_forward(m,d); n=int(T/m.opt.timestep); X=[]
    for i in range(n): p.force(); mujoco.mj_step(m,d); X.append(d.xpos[1][0])
    return (X[-1]-X[n*3//4])/(n/4*m.opt.timestep)>50
if __name__=="__main__":
    S=shapes(); print(len(S),"block shapes in the table:",sorted((len(k),v) for k,v in S.items()),flush=True)
    # formula on the same pushes: L/2e for each side, with L the longest straight guide the block has along the lane
    total=0; bad={.4:0,.5:0,.6:0}; rows=[]
    for cells in sorted(S,key=lambda k:(len(k),k))[1::7]:
        seen=set()
        for M in ROT:
            c=norm(np.array(cells)@M.T)
            if c in seen: continue
            seen.add(c)
        # one pose for each way the shape can lie, up to turns about the push line
        poses={min(norm(np.array(c)@np.array(R).T) for R in ([[1,0,0],[0,1,0],[0,0,1]],[[1,0,0],[0,0,-1],[0,1,0]],[[1,0,0],[0,-1,0],[0,0,-1]],[[1,0,0],[0,0,1],[0,-1,0]])) for c in seen}
        res=[]
        for c in poses:
            sc=scene(c)
            for cube in c:
                if (cube[0]-1,cube[1],cube[2]) in c or cube[0]>0 and any((k,cube[1],cube[2]) in c for k in range(cube[0])): continue
                total+=1; ok={mu:test(c,cube,mu,sc=sc) for mu in bad}
                for mu in bad: bad[mu]+=not ok[mu]
                res.append((c,cube,ok))
        jam=[r for r in res if not r[2][.5]]; rows.append((cells,len(res),len(jam)))
        print(len(cells),"cubes",cells,"pushes",len(res),"| jam at .4:",sum(not r[2][.4] for r in res),".5:",len(jam),".6:",sum(not r[2][.6] for r in res),"| e.g.",jam[:1] and (jam[0][0],jam[0][1]),"%.0fs"%(time.time()-t0),flush=True)
    print("ALL pushes",total,"jam",bad)
