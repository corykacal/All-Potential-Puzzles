import sys; sys.path.insert(0,".."); from solve import *
import random,time
L=open("cands.txt").read().split("\n"); B=[]
for i,l in enumerate(L):
    if l.startswith("moves") and len(L)>i+5:
        r=[x.strip() for x in L[i+1:i+6]]; m=int(l.split()[1]); n=int(l.split()[3])
        if len(r[-1])==6 and m>=17: B.append((m,r))
random.seed(2); random.shuffle(B); seen=set(); t0=time.time()
for m,r in B:
    if time.time()-t0>50: break
    s=read(r)
    if s in seen: continue
    seen.add(s)
    try:x=explore(s,moves,goal,limit=7000)
    except MemoryError: continue
    far=x["_far"]; E=x["_edges"]; cur=s; path=[s]
    while not goal(cur): cur=min((t for _,t in E[cur]),key=far.get); path.append(cur)
    dec=sum(1 for p in path[:-1] if sum(far.get(t,99)>=far[p] for _,t in E[p])>=3)
    g=[[b for a,b in p if a=="G"][0] for p in path]; gm=sum(a!=b for a,b in zip(g,g[1:])); up=sum(b[1]<a[1] for a,b in zip(g,g[1:]))
    print((x["shortest"],len(s),x["states"],x["branching"],x["dead"],dec,gm,up,x["hardest"],x["shortest_solutions"],r),flush=True)
