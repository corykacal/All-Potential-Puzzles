# Roundhouse. Finds cord crossings where every wrong parking breaks two cords. Run: python roundhouse_cords.py
# Roundhouse win signal, third try: raised cords cross the long sides of the cars at 3 possible places per 15 mm unit and side.
# The rim beside the empty siding is blank. Count broken cords for every wrong parking of every car; a seed is accepted if the minimum is >= 2.
import random
home={'d':(0,1,2),'b':(0,0,1),'c':(2,1,2),'a':(2,0,1)}
def car(rim,s,f,n): return [rim[s][u][:] for u in range(f,f+n)]      # unit: [left 3 bits, right 3 bits], from table outward
def rev(c): return [[u[1][::-1],u[0][::-1]] for u in c[::-1]]
def broken(c,rim,s,f): return sum(a!=b for u,v in zip(c,rim[s][f:f+len(c)]) for p,q in zip(u,v) for a,b in zip(p,q))
def trial(rng):
    rim=[[[[0]*3,[0]*3] for _ in range(3)] for _ in range(3)]
    for s in (0,2):
        for u in range(3): rim[s][u]=[[int(rng.random()<.5) for _ in range(3)] for _ in range(2)]
    w=99;cords=[]
    for c,(s0,f0,n) in home.items():
        k=car(rim,s0,f0,n); m=sum(sum(p) for u in k for p in u)
        if m%2 or m<2: return None                 # cords enter and leave, so an even number of ends
        cords.append(m)
        for s in range(3):
            for f in range(0,4-n):
                for r in (0,1):
                    if (s,f,r)!=(s0,f0,0): w=min(w,broken(rev(k) if r else k,rim,s,f))
    return w,sum(cords),rim
rng=random.Random(5); N=200000; ok=0;valid=0;hist={};best=None
for _ in range(N):
    t=trial(rng)
    if t is None: continue
    valid+=1; hist[t[0]]=hist.get(t[0],0)+1
    if t[0]>=2: ok+=1
    if best is None or (t[0],-t[1])>(best[0],-best[1]): best=t
print('patterns tried',N,'valid',valid,'weakest wrong parking breaks k cords:',dict(sorted(hist.items())))
print(f'accepted (every wrong parking breaks >=2): {100*ok/valid:.1f}% of valid patterns; best breaks >= {best[0]} with {best[1]} cord ends on cars')
