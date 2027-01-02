from burr import *
codes={"Bill's Baffling Burr":("50541131042042220633042002226466",6),"Piston":("54551131143202226031140002226060",6),"Love's Dozen":("55550130540004551133440602226060",6),"Unique-10":("54500530403350551133402022226466",8)}
inner=[(x,y,z) for z in range(1,5) for y in range(4,0,-1) for x in range(1,5) if sum(v in(2,3) for v in(x,y,z))>=2]
def beams(L):
    o=(L-6)//2;out=[]
    lo,hi=(0,1),(2,3)
    for ax in range(3):
        for s in (0,1):
            cells=[]
            for a in range(-o,6+o):
                for u in ((1,2) if s==0 else (3,4)):
                    for w in (2,3):
                        # beam along ax, offset in the next axis
                        c=[0,0,0]; c[ax]=a; c[PAIR[ax]]=u; c[3-ax-PAIR[ax]]=w
                        cells.append(tuple(c))
            out.append(cells)
    return out
for PAIR in ((1,2,0),(2,0,1)):
  for name,(code,L) in codes.items():
    B=beams(L); dig={}
    for c,ch in zip(inner,code): dig.setdefault(ch,set()).add(c)
    ok=[]
    for ch in '123456':
        ok.append([i for i,b in enumerate(B) if dig[ch]<=set(b)])
    print(PAIR,name,ok)
    outer=[ [c for c in b if c not in inner] for b in B]
    import itertools as it
    for perm in it.product(*ok):
        if len(set(perm))<6: continue
        parts={ch:sorted(dig[ch]|set(outer[i])) for ch,i in zip('123456',perm)}
        if not all(connected(p) for p in parts.values()): continue
        P=Puzzle(parts); t=time.time(); n,off=P.explore(P.full,stop=lambda g:True)
        lv=P.levels()
        print('  ',perm,n,{P.name(g):v[0] for g,v in off.items()},lv,round(time.time()-t,2),flush=True)
        m=min(c[d] for p in parts.values() for c in p for d in range(3))
        parts={k:[tuple(v-m for v in c) for c in p] for k,p in parts.items()}
        full={c for b in B for c in b}; full={tuple(v-m for v in c) for c in full}; may={tuple(v-m for v in c) for c in inner}
        ways=assemblies(parts,sorted(full-may),sorted(may))
        good=[Puzzle(w).first_level() for w in ways]
        print('   assemblies',len(ways),'with an exit',sorted(g for g in good if g),'solutions',sum(Puzzle(w).separable() for w in ways),round(time.time()-t,1),flush=True)
