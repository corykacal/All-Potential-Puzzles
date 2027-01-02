import sys,random,time
from model import *
seed=int(sys.argv[1]); n=int(sys.argv[2]); T=float(sys.argv[3]); R=random.Random(seed); t0=time.time(); best=[];c=0;ok=0
while time.time()-t0<T:
    c+=1
    S=R.choice([88,96,104]); w=[R.choice([6,7])]*n
    if n==3: p=[R.randrange(10,26,4),R.randrange(36,62,4),R.randrange(68,S-6,4)]
    else: p=[R.randrange(8,18,3),R.randrange(28,42,3),R.randrange(52,66,3),R.randrange(74,S-6,3)]
    L=[R.randrange(28,66,4) for _ in range(n)]; plane=[R.randrange(2) for _ in range(n)]
    end=R.randrange(150,186,6); neck=R.randrange(24,54,6)
    if end-neck<S+8: continue
    H=max(L)+R.choice([3,6,10]); dim=[]
    for _ in range(R.choice([0,1,1,2])): dim.append((R.randrange(neck+20,end-14,4),R.randrange(10,24,4),R.randrange(12,H-8,4)))
    sh=Ship(p,L,w,plane,S); b=Bottle(neck,10,H,end,R.choice([10,18,26]),dim)
    dx=4; x0=-S-68; xs,A,wall,hit=tables(sh,b,dx,15,x0,end-S)
    U=[6]*n
    fin=[k for k,x in enumerate(xs) if x>=10 and not wall[range(n),k,U].any()]
    if not fin or hit[range(n),:,6,6].any(): continue
    r=solve(wall,hit,0,U,(fin[0],fin[-1]),U)
    if r['shortest']<0: continue
    ok+=1; best.append((r['shortest'],r['states'],p,L,w,plane,S,(neck,10,H,end,b.sh,dim),label(r['route'],xs,A,"abcd")))
best.sort(key=lambda b:-b[0]); print(c,ok,[sum(1 for b in best if b[0]==k) for k in range(40)])
for b in best[:5]: print(b)
