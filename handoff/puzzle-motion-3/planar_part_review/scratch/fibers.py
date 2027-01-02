# own check of the 35 fiber cases, written from the tables in the note
from itertools import product, combinations
F,I1,I2,I3,O1,O2,O3='F','I1','I2','I3','O1','O2','O3'
def two():
    s={-2:[I2],-1:[O2],0:[F],1:[],2:[O1],3:[I1]}; t={0:[F],1:[],2:[O3],3:[I3]}
    art=["..##..","..#...","#.#..#","######"]
    ok={(i-2,3-r) for r,l in enumerate(art) for i,c in enumerate(l) if c=='#'}
    P={(a,b):set(s[a]+t[b]) for a,b in ok}
    return P,(0,0),[(3,1),(-2,1),(1,3)]
def three():
    s={-2:[O2],-1:[I2],0:[],1:[I1],2:[O1]}; t={0:[F],1:[F],2:[]}; u={0:[],1:[],2:[I3],3:[O3]}
    P={}
    for a,b,c in product(s,t,u):
        if b==1 and not(a in(-2,0,2) and c in(0,3)): continue
        if b==2 and c==1: continue
        if c==0 and a==0: continue
        if c>=2 and a!=0: continue
        P[a,b,c]=set(s[a]+t[b]+u[c])
    return P,(0,0,1),[(1,2,0),(-1,2,0),(0,2,2)]
def star():
    # coordinates of the Y written as points of a plane grid with three arms
    P={(0,0):{F},(1,0):{O1},(2,0):{I1},(-1,0):{O2},(-2,0):{I2},(0,1):{O3},(0,2):{I3}}
    return P,(0,0),[(2,0),(-2,0),(0,2)]
def cells(V):
    n=len(next(iter(V))) if V else 0; out=[]
    for v in V:
        for d in range(n+1):
            for S in combinations(range(n),d):
                cs=[tuple(x+(i in T) for i,x in enumerate(v)) for r in range(d+1) for T in combinations(S,r)]
                if all(c in V for c in cs): out.append(frozenset(cs))
    return set(out)
def comps(V):
    left=set(V); out=[]
    while left:
        st=[left.pop()]; C=set(st)
        while st:
            v=st.pop()
            for i in range(len(v)):
                for e in(1,-1):
                    w=v[:i]+(v[i]+e,)+v[i+1:]
                    if w in left: left.discard(w); C.add(w); st.append(w)
        out.append(C)
    return out
def collapses(C):
    X=cells(C)
    while len(X)>1:
        for f in X:
            up=[g for g in X if f<g]
            if len(up)==1:
                X-={f,up[0]}; break
        else: return False
    return True
for name,make in(("Y",star),("two bars",two),("three bars",three)):
    P,h,e=make(); n=0
    for hall in(True,False):
        for st in product(("out","in","on"),repeat=3):
            if not hall and "on" in st: continue
            n+=1
            T={F} if hall else set()
            for a,x in enumerate(st,1):
                if x!="out": T.add(f"I{a}")
                if x=="on": T.add(f"O{a}")
            V={c for c,need in P.items() if need<=T}
            Cs=comps(V)
            mark=([h] if hall else [])+[e[a] for a in range(3) if st[a]!="out"]
            assert all(m in V for m in mark) and (h in V)==hall
            assert all((e[a] in V)==(st[a]!="out") for a in range(3))
            part={m:next(i for i,C in enumerate(Cs) if m in C) for m in mark}
            assert set(part.values())==set(range(len(Cs)))
            for a in range(3):
                if st[a]!="out" and hall: assert (part[e[a]]==part[h])==(st[a]=="on")
            for a,b in combinations([a for a in range(3) if st[a]!="out"],2):
                if part[e[a]]==part[e[b]]: assert hall and st[a]==st[b]=="on"
            assert all(collapses(C) for C in Cs)
    print(name,len(P),"settings",n,"cases fine")
