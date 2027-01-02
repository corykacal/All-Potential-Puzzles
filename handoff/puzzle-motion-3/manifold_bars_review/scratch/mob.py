# examine 3-bar machines with an odd band: is the piece a surface with boundary? which boundary arcs are box sections?
import sys
from itertools import combinations, product
def analyse(sizes, studs, show=True):
    N=len(sizes)
    P={p for p in product(*map(range,sizes)) if not any((p[i],p[j]) in b for (i,j),b in studs.items())}
    def sh(p,i,d):
        q=p[:i]+(p[i]+d,)+p[i+1:]
        return q if q in P else None
    steps=[(i,d) for i in range(N) for d in (1,-1)]
    left=set(P); res=[]
    while left:
        comp={left.pop()}; todo=list(comp)
        while todo:
            x=todo.pop()
            for s in steps:
                y=sh(x,*s)
                if y and y not in comp: comp.add(y); todo.append(y)
        left-=comp
        ok=True; rim=set()
        for x in comp:
            st=[s for s in steps if sh(x,*s)]
            adj={s:[t for t in st if t[0]!=s[0] and sh(sh(x,*s),*t)] for s in st}
            if not st: ok=False; break
            if any(len(a)>2 or len(a)==0 for a in adj.values()): ok=False; break
            seen={st[0]}; todo=[st[0]]
            while todo:
                for b in adj[todo.pop()]:
                    if b not in seen: seen.add(b); todo.append(b)
            if len(seen)<len(st): ok=False; break
            for s in st:
                if len(adj[s])==1: rim.add(frozenset((x,sh(x,*s))))
        F=[(x,i,j) for x in comp for i,j in combinations(range(N),2) if sh(x,i,1) and sh(x,j,1) and sh(sh(x,i,1),j,1)]
        E=[(x,i) for x in comp for i in range(N) if sh(x,i,1)]
        side={}
        for x,i,j in F:
            for e,w in (((x,i),1),((sh(x,i,1),j),1),((sh(x,j,1),i),-1),((x,j),-1)): side.setdefault(e,[]).append(((x,i,j),w))
        nb={f:[] for f in F}
        for l in side.values():
            if len(l)==2:
                (f,v),(h,w)=l; nb[f].append((h,-v*w)); nb[h].append((f,-v*w))
        ori=True; col={}
        for f0 in F:
            if f0 in col: continue
            col[f0]=1; todo=[f0]
            while todo:
                f=todo.pop()
                for h,w in nb[f]:
                    if h not in col: col[h]=col[f]*w; todo.append(h)
                    elif col[h]!=col[f]*w: ori=False
        res.append((len(comp),'surface' if ok else 'no surface','chi',len(comp)-len(E)+len(F),'orientable' if ori else 'NOT orientable','rim edges',len(rim)))
    return res,P
if __name__=='__main__':
    print(analyse([4,4,4],{(0,1):{(2,1),(3,1),(3,2)},(0,2):{(1,1)},(1,2):{(0,3),(2,2)}})[0])
