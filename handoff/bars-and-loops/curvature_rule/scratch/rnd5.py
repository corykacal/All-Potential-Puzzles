import sys, random, itertools, time
from spec import npc
from pat import search, component, pi1
d=int(sys.argv[1]) if __name__=="__main__" else 5; seed=int(sys.argv[2]) if __name__=="__main__" else 0; T=float(sys.argv[3]) if __name__=="__main__" else -1; random.seed(seed)
N=1<<d
def corner(R):
    L=list(R); random.shuffle(L)
    for v in L:
        nb=[i for i in range(d) if v^(1<<i) in R]
        for i,j,k in itertools.combinations(nb,3):
            a,b,c=1<<i,1<<j,1<<k
            if v^a^b in R and v^a^c in R and v^b^c in R and v^a^b^c not in R: return v,a,b,c
def gen():
    p=random.uniform(.3,.75)
    R={v for v in range(N) if random.random()<p}
    for _ in range(400):
        c=corner(R)
        if c is None: return R
        v,a,b,e=c
        if random.random()<.25: R.add(v^a^b^e)
        else: R.discard(random.choice([v,v,v^a,v^b,v^e,v^a^b,v^a^e,v^b^e]))
    return None
if __name__!="__main__": T=-1
t=time.time(); n=loops=nf=0; best=0
while time.time()-t<T:
    R=gen()
    if not R: continue
    S=max((component(d,R,v) for v in R),key=len)
    n+=1
    r=search(d,S,limit=3000)
    if r is None: continue
    if r=='notfree': nf+=1; print('notfree',sorted(S)); continue
    loops+=1
    if r[0]!='none': print('FOUND',len(S),r,flush=True); best+=1
    if best>=5: break
if __name__=="__main__": print('samples',n,'with loops',loops,'notfree',nf,'found',best)
