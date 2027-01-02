# homogeneous noncommutative Groebner basis over F_p in two letters 0<1 , deglex; words are strings over 'xy'
import sys, itertools, time
def add(f,g,c,p):
    for w,a in g.items():
        b=(f.get(w,0)+c*a)%p
        if b: f[w]=b
        else: f.pop(w,None)
def nf(f,G,p,order):
    # G: dict LM -> tail (monic), returns normal form; order: bigger = larger key
    import heapq
    res={}
    f=dict(f)
    while f:
        w=max(f,key=order); c=f.pop(w)
        hit=None
        for m,t in G.items():
            i=w.find(m)
            if i>=0: hit=(m,t,i); break
        if hit is None: res[w]=c; continue
        m,t,i=hit; L,R=w[:i],w[i+len(m):]
        for u,a in t.items():
            v=L+u+R
            b=(f.get(v,0)-c*a)%p
            if b: f[v]=b
            else: f.pop(v,None)
    return res
def gb(rels,p,D,order,verbose=True):
    """rels: list of homogeneous polys; returns LMs up to degree D"""
    G={}
    pend={}
    for r in rels:
        pend.setdefault(len(next(iter(r))),[]).append(r)
    bydeg={}
    for d in range(1,D+1):
        new=pend.get(d,[])[:]
        # overlaps of total degree d
        keys=list(G)
        for m in keys:
            for m2 in keys:
                k=len(m)+len(m2)-d
                if 0<k<min(len(m),len(m2)) and m[len(m)-k:]==m2[:k]:
                    f={}
                    add(f,{u+m2[k:]:a for u,a in G[m].items()},1,p)
                    add(f,{m[:len(m)-k]+u:a for u,a in G[m2].items()},-1,p)
                    new.append(f)
        for f in new:
            g=nf(f,G,p,order)
            if g:
                w=max(g,key=order); c=pow(g[w],-1,p)
                tail={u:a*c%p for u,a in g.items() if u!=w}
                G[w]=tail; bydeg.setdefault(d,[]).append((w,len(tail)))
                if verbose: print('deg',d,'LM',w,'terms',len(tail)+1,flush=True)
    return G
def lam(N,p):
    f={}
    for t in itertools.product('xy',repeat=N):
        w=''.join(t)
        if 'x' in w and 'y' in w: f[w]=p-1
    return f
def hilb(LMs,D):
    # count words avoiding LMs, by dynamic programming on automaton (brute force by suffix)
    L=max(map(len,LMs)) if LMs else 1
    st={'':1}; out=[1]
    for d in range(1,D+1):
        ns={}
        for s,c in st.items():
            for a in 'xy':
                t=s+a
                if any(t.endswith(m) for m in LMs): continue
                t=t[-(L-1):] if L>1 else ''
                ns[t]=ns.get(t,0)+c
        st=ns; out.append(sum(ns.values()))
    return out
def expected(Ns,D):
    # 1/(1-2z+sum z^N)
    a=[0]*(D+1); a[0]=1
    for d in range(1,D+1):
        a[d]=2*a[d-1]-sum(a[d-N] for N in Ns if d>=N)
    return a
if __name__=="__main__":
    p=int(sys.argv[1]); Ns=list(map(int,sys.argv[2].split(','))); D=int(sys.argv[3])
    order=(lambda w:w.replace('x','b').replace('y','a')) if len(sys.argv)<5 else (lambda w:w)
    t=time.time()
    G=gb([lam(N,p) for N in Ns],p,D,order)
    print('hilb',hilb(list(G),D)); print('exp ',expected(Ns,D)); print(time.time()-t)
