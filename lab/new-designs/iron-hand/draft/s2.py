from s1 import *
import json
def build(g):
    e0=crescent(g["re"],g["oe"]); m=crescent(g["rm"],g["om"])
    def eye(ls):
        e=e0
        for a,L in ls: e=e.union(lash(g["re"],a,L,g["w"]))
        return e
    l=eye(g["L"]); r=eye(g["R"]) if g["R"] else affinity.scale(l,-1,1,origin=(0,0))
    for a,dp,w in g["bites"]:
        t=math.radians(a); m=m.difference(at(disc2(w),(g["rm"]-dp+w)*math.cos(t),(g["rm"]-dp+w)*math.sin(t)))
    for a,L in g["bumps"]: m=m.union(lash(g["rm"],a,L,5))
    if m.geom_type!="Polygon": return None
    n=at(disc2(g["nr"]),0,g["ny"])
    for a,L in g["nose"]: n=n.union(at(rot(rect2(0,-2.2,L,2.2).buffer(.6),a),0,g["ny"]))
    return [l,r,m],[(-g["x"],g["y"]),(g["x"],g["y"]),(0,g["my"])],(n if g["nr"]>0 else None)
def rnd(R,sym):
    ls=lambda k:[[R.randrange(0,181,15),R.choice([4,5.5,7,8.5,10])] for _ in range(k)]
    return dict(re=R.choice([15,16,17,18]),oe=R.choice([8,9,10,11]),rm=R.choice([24,26,28,30]),om=R.choice([12,14,16,18]),w=3.6,
      L=ls(R.randint(1,4)),R=None if sym else ls(R.randint(1,4)),bites=[[R.randrange(0,181,15),R.choice([3,5,7]),R.choice([5,7,9])] for _ in range(R.randint(0,2))],
      bumps=[[R.randrange(0,181,15),R.choice([3,5,7])] for _ in range(R.randint(0,2))],x=R.choice([18,20,22,24]),y=R.choice([18,20,22,24]),my=R.choice([-12,-15,-18,-21]),
      nr=R.choice([0,3,4,5,6]),ny=R.choice([2,5,8,11,14]),nose=[[R.randrange(0,360,15),R.choice([6,8,10,12])] for _ in range(R.randint(0,3))])
def mutate(g,R,sym):
    h=rnd(R,sym); g=json.loads(json.dumps(g)); 
    for _ in range(R.choice([1,1,2,3])):
        k=R.choice([k for k in g if k!="w" and not(sym and k=="R")])
        if k in("L","R","bites","bumps","nose") and g[k] and R.random()<.7:
            i=R.randrange(len(g[k]));
            if R.random()<.3: g[k].pop(i)
            elif h[k]: g[k][i]=h[k][0]
            if k in("L","R") and not g[k]: g[k]=h[k] or [[90,5.5]]
        else: g[k]=h[k]
    return g
CYC=[("sad","happy"),("happy","asleep"),("asleep","sad")]
def score(g):
    b=build(g)
    if not b: return -1,None
    f=free_space(*b); r=measure(f)
    if not r: return -1,None
    res,fr=r
    if any(res[c] is None for c in CYC): return -.5,None
    v=[res[c] for c in CYC]; extra=sum(res[a,b] is not None for a,b in(("sad","angry"),))
    return min(v)+.15*sum(v)+.5*extra-.15*(len(g["L"])+len(g["R"] or [])+len(g["bites"])+len(g["bumps"])+len(g["nose"])),res
if __name__=="__main__":
    seed=int(sys.argv[1]); sym=sys.argv[2]=="1"; T=float(sys.argv[3]); R=random.Random(seed); t0=time.time(); best=[]; n=0
    pool=[]
    while time.time()-t0<T*.35:
        g=rnd(R,sym); s,r=score(g); n+=1; pool.append((s,json.dumps(g),r)); pool.sort(key=lambda x:-x[0]); pool=pool[:12]
    print("random",n,[round(p[0],1) for p in pool[:6]])
    while time.time()-t0<T:
        p=R.choice(pool); g=mutate(json.loads(p[1]),R,sym); s,r=score(g); n+=1
        if s>=pool[-1][0] and json.dumps(g) not in [q[1] for q in pool]: pool.append((s,json.dumps(g),r)); pool.sort(key=lambda x:-x[0]); pool=pool[:12]
    print(n,pool[0][0],pool[0][2]); json.dump([(p[0],json.loads(p[1])) for p in pool],open(f"pool_{seed}_{int(sym)}.json","w"))
