import sys,random,time
from coarse import *
seed=int(sys.argv[1]); n=int(sys.argv[2]); T=float(sys.argv[3]); dims=eval(sys.argv[4]); R=random.Random(seed); t0=time.time(); best=[];c=0
def design(R,n,dims):
    S=R.choice([84,92,100,108]); w=[R.choice([6,7])]*n
    if n==3: p=[R.randrange(8,30,3),R.randrange(32,66,3),R.randrange(66,S-4,3)]
    elif n==2: p=[R.randrange(8,46,3),R.randrange(50,S-4,3)]
    else: p=[R.randrange(8,20,3),R.randrange(26,44,3),R.randrange(50,68,3),R.randrange(72,S-4,3)]
    L=[R.randrange(24,66,3) for _ in range(n)]; plane=[R.randrange(2) for _ in range(n)]
    end=R.randrange(150,192,4); neck=R.randrange(20,56,4); H=max(L)+R.choice([2,4,8]); dim=[]
    for _ in range(R.choice(dims)): dim.append((R.randrange(neck+16,end-14,4),R.randrange(10,26,4),R.randrange(12,H-6,4)))
    return p,L,w,plane,S,(neck,10,H,end,R.choice([8,16,24,40]),dim)
if __name__=="__main__":
    while time.time()-t0<T:
        D=design(R,n,dims); p,L,w,plane,S,B=D
        if B[3]-B[0]<S+4: continue
        c+=1; sh=Ship(p,L,w,plane,S); b=Bottle(*B); xs,wall,hit=coarse(sh,b,4,-S-68,B[3]-S); U=[2]*n
        fin=[k for k,x in enumerate(xs) if x>=10 and not wall[range(n),k,U].any()]
        if not fin or any(hit[i,j,2,2] for i in range(n) for j in range(n)): continue
        r=solve(wall,hit,0,U,(fin[0],fin[-1]),U)
        if r['shortest']<0: continue
        best.append((r['shortest'],r['states'],D,clabel(r['route'],xs)))
    best.sort(key=lambda b:-b[0]); print(c,len(best),[sum(1 for b in best if b[0]==k) for k in range(30)])
    for b in best[:4]: print(b)
