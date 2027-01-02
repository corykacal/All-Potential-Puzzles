# smallest reversible deterministic two-tunnel device without interacting tunnels whose tunnels are still not independent
import itertools
# build the 10-state example: side-0 chains A=[0,1], B=[2,3,4]; side-1 chains A'=[5,6], B'=[7,8,9]
t2={0:1,2:3,3:4,5:6,7:8,8:9}
t1={0:7,1:6,2:5,3:8,4:9}
def mk(t1,t2,n):
    inv=lambda t:{v:k for k,v in t.items()}
    return [t1,inv(t1),t2,inv(t2)]
M=mk(t1,t2,10)
def av(s,M):return tuple(s in m for m in M)
def interacting(M,states):
    for s in states:
        for k in range(4):
            if s in M[k]:
                r=M[k][s]
                o=(2,3) if k<2 else (0,1)
                if any((s in M[j])!=(r in M[j]) for j in o): return True
    return False
print("interacting",interacting(M,range(10)))
def legal(s,w):
    for k in w:
        if s not in M[k]: return False
        s=M[k][s]
    return True
print("t2 t2",legal(0,[2,2]),"t1 t2 t2",legal(0,[0,2,2]))
def lang_eq_product(M,s0,n):
    # product iff after every word, the t2-projection alone decides; check by exploring pairs (state, state after t2-part only, state after t1-part only)
    seen={(s0,s0,s0)};st=list(seen)
    while st:
        s,x,y=st.pop()
        for k in range(4):
            a=s in M[k]; z=(y if k<2 else x); b=z in M[k]
            if a!=b: return False
            if a:
                t=(M[k][s],x if k<2 else M[k][x], M[k][y] if k<2 else y)
                if t not in seen: seen.add(t);st.append(t)
    return True
print("product",lang_eq_product(M,0,10))
# search smaller
def partial_inj(n):
    for r in range(n+1):
        for dom in itertools.combinations(range(n),r):
            for im in itertools.permutations(range(n),r):
                yield dict(zip(dom,im))
for n in range(1,5):
    found=0
    P=list(partial_inj(n))
    for a in P:
        for b in P:
            m=mk(a,b,n)
            if interacting(m,range(n)):continue
            if not lang_eq_product(m,0,n): found+=1; ex=(a,b)
            if found: break
        if found: break
    print(n,len(P),"found" if found else "none", ex if found else "")
