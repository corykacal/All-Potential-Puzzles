import sys, time, random; sys.path.insert(0,'handoff/open-questions/counterexamples/partial/geometry')
from selector import *
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
mode = sys.argv[2] if len(sys.argv)>2 else 'nominal'
T=time.time(); cnt=0; bad=0; hist={}
while time.time()-T < float(sys.argv[3]) if len(sys.argv)>3 else 200:
    n=random.choice([3,4,4,5])
    k=random.choice([2,3,3,4,5])
    plates=[]
    ntri=0
    for _ in range(k):
        d=random.choice([1,2,2,2,3,3])
        if d==3:
            if ntri>=2: d=2
            else: ntri+=1
        bars=random.sample(range(n),d)
        plates.append([(i,random.choice((1,-1))) for i in bars])
    b=c=None
    if mode=='cutoffs':
        b=[[Fr(random.randrange(0,32),96) for _ in p] for p in plates]   # 0 <= b < 1/3
        c=[[Fr(random.randrange(101,129),8) for _ in p] for p in plates]  # 12.5 < c <= 16
    if mode=='shift':
        e=Fr(random.choice([1,2,3]),8)   # e < 1/2
        b=[];c=None
        for p in plates:
            d=len(p); sh=[(Fr(random.randint(-8,8),8)*e, Fr(random.randint(-8,8),8)*e) for _ in p]
            if d==1: b.append([Fr(1,4)+(sh[0][0]+sh[0][1])/8])
            elif d==2: b.append([Fr(1,4)+(sh[0][0]+sh[0][1])/8, Fr(1,4)-sh[1][0]/8])
            else: b.append([Fr(1,4)+(sh[0][0]+sh[0][1])/8, Fr(1,4)-sh[1][0]/8, Fr(1,4)-sh[2][1]/8])
    f,cl=continuous(n,plates,b=b,c=c,reduced=True); g,ck=cubical(n,plates)
    x,y=betti(f,cl),betti(g,ck); cnt+=1
    key=str(y); hist[key]=hist.get(key,0)+1
    if x!=y: bad+=1; print('MISMATCH',n,plates,b,c,x,y,flush=True)
print(mode,'cases',cnt,'mismatches',bad,'cubical betti histogram',hist)
