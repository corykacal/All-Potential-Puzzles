import sys, random, itertools, time
from spec import npc, euler
from pat import search, component, pi1, convex_sets, potential, comps, mul, inv, root_exp
from rnd5 import corner
d=5; N=32
E0=[1, 2, 5, 6, 7, 9, 10, 11, 14, 16, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30]
def hit(E):
    r=search(d,E,limit=4000)
    return r if r and r!='notfree' and r[0]!='none' else None
def repair(R):
    for _ in range(60):
        c=corner(R)
        if c is None: break
        v,a,b,e=c
        if random.random()<.4: R.add(v^a^b^e)
        else: R.discard(random.choice([v,v^a,v^b,v^e,v^a^b,v^a^e,v^b^e]))
    else: return None
    if not R: return None
    return max((component(d,R,v) for v in R),key=len)
if __name__=='__main__':
    random.seed(int(sys.argv[1])); T=float(sys.argv[2]); t=time.time()
    cur=set(E0); best=len(cur); rb=hit(cur); print(best,euler(d,cur),flush=True)
    cost=lambda E: len(E)+3*(1-euler(d,E))
    bc=cost(cur); gb=bc
    while time.time()-t<T:
        R=set(cur)
        for _ in range(random.choice([1,1,2,2,3,4])):
            v=random.randrange(N)
            if random.random()<.65: R.discard(v)
            else: R.add(v)
        R=repair(R)
        if not R or R==cur: continue
        c=cost(R)
        if c<=bc+random.choice([0,0,0,1,2]):
            r=hit(R)
            if r:
                cur=R; bc=c
                if c<gb:
                    gb=c; print(c,len(R),'chi',euler(d,R),r,flush=True)
