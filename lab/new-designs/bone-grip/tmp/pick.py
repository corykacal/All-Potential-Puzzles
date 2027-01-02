import sys,time; sys.path.insert(0,".."); from solve import *
seen=set(); t0=time.time()
for f,mn,mx in (("m3.txt",5,6),("m1.txt",5,6)):
  for L in open(f):
    if "n=" not in L: continue
    v=int(L.split(" n=")[0]); st=[tuple(map(float,p.split(","))) for p in L.split(":")[1].split()]
    if not mn<=len(st)<=mx or v<16 or time.time()-t0>95: continue
    r=explore(START,Game(st).strokes,WIN); k=(r["shortest"],r["states"])
    if k in seen or r["shortest"] is None: continue
    seen.add(k); back=sum(l[0]!="cuff" and l[1]<0 for l in r["route"])
    print(v,len(st),k,"branch",r["branching"],"inward",back,"R",[best(st,R) for R in(6,6.5,7.5,8)],st,flush=True)
