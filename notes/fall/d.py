# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys, time, itertools
D3=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
D2=[(1,0,0),(-1,0,0),(0,0,1),(0,0,-1)]
def norm(c):
    m=[min(q[i] for q in c) for i in range(3)]
    return tuple(sorted((q[0]-m[0],q[1]-m[1],q[2]-m[2]) for q in c))
def grow(n,D):
    S={((0,0,0),)}; out=[S]
    for _ in range(n-1):
        T=set()
        for c in S:
            s=set(c)
            for q in c:
                for d in D:
                    r=(q[0]+d[0],q[1]+d[1],q[2]+d[2])
                    if r not in s: T.add(norm(c+(r,)))
        S=T; out.append(S)
    return out
def canon(c,flat=False):
    best=None
    for sx in (1,-1):
        for sy in (1,-1):
            for sw in ((0,) if flat else (0,1)):
                r=norm([((sx*q[0],sy*q[1]) if not sw else (sy*q[1],sx*q[0]))+(q[2],) for q in c])
                if best is None or r<best: best=r
    return best
def places(R,sh):
    out=[]; q0=sh[0]
    for c in R:
        o=(c[0]-q0[0],c[1]-q0[1],c[2]-q0[2]); s=frozenset((q[0]+o[0],q[1]+o[1],q[2]+o[2]) for q in sh)
        if s<=R: out.append((o,s))
    return out
def touch(s,t):
    return any((q[0]+d[0],q[1]+d[1],q[2]+d[2]) in t for q in s for d in D3)
def latch(R,h,f,D,model):
    """states: hand place, pawl place; returns the turn graph"""
    H=dict(places(R,h)); F=dict(places(R,f))
    if len(H)<3 or len(F)<2: return None
    ok={(a,b) for a in H for b in F if not (H[a]&F[b])}
    add=lambda a,d:(a[0]+d[0],a[1]+d[1],a[2]+d[2])
    dn=(0,0,-1)
    def end(s):
        while (s[0],add(s[1],dn)) in ok: s=(s[0],add(s[1],dn))
        return s
    rest=[s for s in ok if (s[0],add(s[1],dn)) not in ok]
    T={}
    for s in rest:
        o=set()
        for d in D:
            one=(add(s[0],d),s[1]); two=(add(s[0],d),add(s[1],d))
            a=one in ok; b=two in ok
            if a: o.add(end(one))
            if b and (model=="any" or (model=="touch" and touch(H[s[0]],F[s[1]])) or (model=="must" and not a)): o.add(end(two))
        o.discard(s); T[s]=o
    return T
def releasable(T):
    for a in T:
        for c in T[a]:
            if a not in T[c]:
                seen={c}; st=[c]
                while st:
                    x=st.pop()
                    for y in T[x]:
                        if y not in seen: seen.add(y); st.append(y)
                if a in seen: return a,c
    return None
def show(R,w):
    xs=[q[0] for q in R]; zs=[q[2] for q in R]
    return w
if __name__=="__main__":
    dim=sys.argv[1]; N=int(sys.argv[2]); K=int(sys.argv[3]); D=D2 if dim=="2" else D3
    t0=time.time(); P=grow(N,D); sh=[c for k in range(K) for c in sorted(P[k])]
    for n in range(4,N+1):
        rooms={canon(c,dim=="2") for c in P[n-1]}; cnt={m:0 for m in ("must","touch","any")}; ex={}
        for R in sorted(rooms):
            R=frozenset(R)
            for h in sh:
                for f in sh:
                    if len(h)+len(f)>n: continue
                    for m in cnt:
                        T=latch(R,h,f,D,m)
                        if T and releasable(T):
                            cnt[m]+=1; k=(len(h)+len(f)); 
                            if m not in ex or k<ex[m][0]: ex[m]=(k,sorted(R),h,f)
        print(dim,"cells",n,"rooms",len(rooms),"latches",cnt,"%.0fs"%(time.time()-t0),flush=True)
        for m in ex: print("   ",m,ex[m])
