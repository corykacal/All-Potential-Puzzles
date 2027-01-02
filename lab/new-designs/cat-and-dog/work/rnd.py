import random,subprocess,sys
from itertools import product
seed,n,up,N,cnt=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]); R=random.Random(seed)
seen=set(); rows=[]
while len(seen)<cnt:
    leg=R.choice([1,2]); k=R.choice([2,2,2,3]) if N>5 else 2
    i=R.randrange(0,N//2); j=R.randrange(N//2+1 if N>4 else N//2,N)
    L=[leg if x in(i,j) else R.choice([0,0,0,1]) if leg==2 else 0 for x in range(N)]
    H=[R.choice([0,1,2]) for _ in range(N)]
    key=(tuple(L),tuple(H))
    if key in seen: continue
    seen.add(key)
    r=subprocess.run(["./g",str(n),up,"".join(map(str,L)),"".join(map(str,H)),"2"],capture_output=True,text=True).stdout.strip()
    rows.append((int(r.split("max=")[1].split()[0]),r))
rows.sort(reverse=True)
for m,r in rows[:8]: print(r)
