"""Glue scaled and turned copies of the corridor loop and look for K4."""
import sys,time,random
from itertools import product,permutations,combinations
F=["o#ooo","o###o","ooooo","o###o","ooo#o"]
C={(a,b) for a in range(5) for b in range(5) if F[a][b]=='o'}
LOOP={(0,1):C,(1,2):C,(0,2):{(b,a) for a,b in C}}
def scale(T,k):
    out={}
    for f,S in T.items():
        U={(k*a,k*b) for a,b in S}
        for a,b in S:
            if (a+1,b) in S: U|={(k*a+i,k*b) for i in range(k)}
            if (a,b+1) in S: U|={(k*a,k*b+i) for i in range(k)}
        out[f]=frozenset(U)
    return out
def turn(T,p,fl):
    out={}
    for (i,j),S in T.items():
        U={((-a if fl[i] else a),(-b if fl[j] else b)) for a,b in S}
        i2,j2=p[i],p[j]
        if i2>j2: i2,j2=j2,i2; U={(b,a) for a,b in U}
        out[i2,j2]=U
    return norm(out)
def norm(T):
    lo=[min([c[0] for (i,j),S in T.items() if i==k for c in S]+[c[1] for (i,j),S in T.items() if j==k for c in S]) for k in range(3)]
    return {(i,j):frozenset((a-lo[i],b-lo[j]) for a,b in S) for (i,j),S in T.items()}
def size(T): return [1+max([c[0] for (i,j),S in T.items() if i==k for c in S]+[c[1] for (i,j),S in T.items() if j==k for c in S]) for k in range(3)]
def positions(T):
    xy,xz,yz=T[0,1],T[0,2],T[1,2]
    Y,Z={},{}
    for a,b in xy: Y.setdefault(a,[]).append(b)
    for a,b in xz: Z.setdefault(a,[]).append(b)
    return {(x,y,z) for x in Y if x in Z for y in Y[x] for z in Z[x] if (y,z) in yz}
def nb(p):
    x,y,z=p
    return ((x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1))
def parts(P):
    P=set(P);out=[]
    while P:
        st=[P.pop()];K=set(st)
        while st:
            for q in nb(st.pop()):
                if q in P: P.remove(q);K.add(q);st.append(q)
        out.append(K)
    return out
def core(K):
    adj={p:{q for q in nb(p) if q in K} for p in K}
    st=[p for p in K if len(adj[p])<2]
    while st:
        p=st.pop()
        if p not in adj: continue
        for q in adj.pop(p):
            adj[q].discard(p)
            if len(adj[q])<2: st.append(q)
    return adj
def kind(K):
    adj=core(K)
    br=[p for p in adj if len(adj[p])>2]
    b1=sum(map(len,adj.values()))//2-len(adj)+1 if adj else 0
    ends=[]
    for v in br:
        for q in adj[v]:
            a,b=v,q
            while len(adj[b])==2:
                a,b=b,next(r for r in adj[b] if r!=a)
            ends.append((v,b))
    return b1,br,ends
W=128
def board(S,off=0): 
    v=0
    for a,b in S: v|=1<<((a+off)*W+b+off)
    return v
def okface(U):
    h=U&(U>>1);v=U&(U>>W)
    if h&(h>>W): return False
    return U.bit_count()-h.bit_count()-v.bit_count()==1   # one tree if connected
def conn(S):
    S=set(S);st=[S.pop()]
    while st:
        a,b=st.pop()
        for q in ((a+1,b),(a-1,b),(a,b+1),(a,b-1)):
            if q in S: S.remove(q);st.append(q)
    return not S
def glue(T1,T2,need,found,deadline,cap=10**9):
    """All unions of T1 and translates of T2 with tree faces. Calls found(T,K,b1)."""
    s1,s2=size(T1),size(T2);M=max(s2)+1
    B1={f:board(S,M) for f,S in T1.items()};B2={f:board(S) for f,S in T2.items()}
    ok={}
    for f in T1:
        i,j=f;g=set()
        for a in range(-s2[i]+1,s1[i]):
            for b in range(-s2[j]+1,s1[j]):
                t=B2[f]<<((a+M)*W+b+M)
                if t&B1[f] and okface(B1[f]|t): g.add((a,b))
        ok[f]=g
        if not g: return
    P1=positions(T1);P2=list(positions(T2));by={}
    for a,c in ok[0,2]: by.setdefault(a,[]).append(c)
    for a,b in ok[0,1]:
        for c in by.get(a,()):
            if (b,c) not in ok[1,2]: continue
            if time.time()>deadline: return
            sh=[(x+a,y+b,z+c) for x,y,z in P2]
            if sum(p in P1 for p in sh)<2: continue
            T={f:T1[f]|{(u+(a,b,c)[f[0]],v+(a,b,c)[f[1]]) for u,v in T2[f]} for f in T1}
            if not all(conn(S) for S in T.values()): continue
            for K in parts(positions(T)):
                if len(K)<48: continue
                b1,br,ends=kind(K)
                if b1>=need: found(T,K,b1,br,ends)
def copies(T):
    seen=[]
    for p in permutations(range(3)):
        for fl in product((0,1),repeat=3):
            U=turn(T,p,fl)
            if U not in seen: seen.append(U)
    return seen
def isk4(b1,br,ends): return b1==3 and len(br)==4 and len(set(ends))==12 and all(a!=b for a,b in ends)
if __name__=='__main__':
    t0=time.time();lim=float(sys.argv[1])
    assert [len(K) for K in parts(positions(LOOP))].count(48)==1
    thetas={}
    for k,l in ((1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(1,3),(3,1)):
        T1=scale(LOOP,k);n=0
        for T2 in copies(scale(LOOP,l)):
            def found(T,K,b1,br,ends):
                global n
                n+=1
                T=norm(T);key=tuple(sorted((f,S) for f,S in T.items()))
                if key not in thetas: thetas[key]=(sorted(size(T)),b1,len(br),len(K))
            glue(T1,T2,2,found,t0+lim)
        print(k,l,n,len(thetas),round(time.time()-t0,1),flush=True)
        if time.time()>t0+lim: break
    import pickle;pickle.dump(thetas,open('thetas.pkl','wb'))
    from collections import Counter
    print(Counter((b,r) for s,b,r,c in thetas.values()).most_common(10));print(sorted(s for s,b,r,c in thetas.values())[:5])
