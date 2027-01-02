"""Rebuild the 11, 13 and 15 reading flag rows (universal_layers) and the 17 and grouped rows (universal_axes) from the prose."""
import itertools, random
def faces_of(fac):
    K=set()
    for f in fac:
        for r in range(1,len(f)+1): K|=set(map(frozenset,itertools.combinations(f,r)))
    return K
def flags(K):
    K=sorted(K,key=lambda f:(len(f),sorted(f))); out=[]
    def go(ch):
        out.append(tuple(ch))
        for f in K:
            if ch[-1]<f: go(ch+[f])
    for f in K: go([f])
    return out
def grouped(K,F,h,q,ranks):
    """rows for lower ranks a in ranks; group width q"""
    rows=[]
    lab={c:sorted([f for f in K if len(f)==c],key=sorted) for c in range(1,h+1)}
    for a in ranks:
        hi=list(range(a+1,h+1)); groups=[hi[i:i+q] for i in range(0,len(hi),q)]
        for G in groups:
            b=len(G)
            for c in range(1,h+1):
                for rev in(0,1):
                    o=lab[c][::-1] if rev else lab[c]; m=len(o); pos={x:i+1 for i,x in enumerate(o)}
                    L=[0]*(m+1);L[m]=1
                    for i in range(m-1,-1,-1):L[i]=b*L[i+1]+1
                    D=2*b*L[0]+1
                    if rev and a==h-1: z=L[0]; L=[x+z for x in L]
                    w={}
                    for T in F:
                        x=max([pos[f] for f in T if f in pos],default=0)
                        w[T]=D-b*L[x] if len(T)==a else L[x] if len(T) in G else 0
                    rows.append((w,D))
    return rows
def parity_rows(F,h,A_on=True):
    full=[T for T in F if len(T)==h]; low=[T for T in F if len(T)==h-1]
    def word(T):
        p=frozenset();w=[]
        for f in T: w+=sorted(f-p);p=f
        return tuple(w)
    inv=lambda w:sum(w[i]>w[j] for i in range(h) for j in range(i+1,h))%2
    rows=[]
    for par in(0,1):
        L=sorted([T for T in full if inv(word(T))==par],key=word); M=len(L)
        for rev in(0,1):
            o=L[::-1] if rev else L; s={T:0 for T in full}; s.update({T:i+1 for i,T in enumerate(o)})
            if A_on: D=2*M+1;A=0 if rev else M+1
            else: D=max(M,1) if M==0 else M;A=0
            w={T:0 for T in F}
            for T in full:w[T]=A+s[T]
            for f in low:w[f]=D-A-max([s[T] for T in full if set(f)<set(T)],default=0)
            rows.append((w,D))
    return rows
def single_edge(K,F):
    """four orders, ranks 1 vs 2, h=3"""
    rows=[]
    for order,up in(((1,2,3),1),((3,2,1),1),((2,3,1),0),((1,3,2),0)):
        sc={f:0 for f in K}; p=0
        for c in order[1:]:
            for f in sorted([f for f in K if len(f)==c],key=sorted,reverse=not up): sc[f]=p;p+=1
        L=max(p-1,0); w={}
        for T in F: w[T]=L+1+sc[T[0]] if len(T)==1 else L-max(sc[f] for f in T) if len(T)==2 else 0
        rows.append((w,2*L+1,up,order))
    return rows
def quad(K,F):
    rows=parity_rows(F,3)+[(w,d) for w,d,up,o in single_edge(K,F) if up]
    lab={c:sorted([f for f in K if len(f)==c],key=sorted) for c in(1,2,3)}
    for a in(1,2,3):
        for k,b in enumerate([x for x in(1,2,3) if x!=a]):
            o=lab[a][::-1] if k else lab[a]; t={f:i+1 for i,f in enumerate(o)}; Q={f:(j+1)*(len(lab[a])+1) for j,f in enumerate(lab[b])}
            A,B=len(lab[a]),len(lab[b]); R=B*(A+1)+A; D=2*R+1; w={}
            for T in F:
                if len(T)==3: w[T]=next(t[f] for f in T if f in t)
                elif len(T)==2: w[T]=0 if any(f in t for f in T) else next(Q[f] for f in T if f in Q)
                else:
                    f=T[0]; w[T]=D-(t[f] if f in t else Q[f]+A if f in Q else R)
            rows.append((w,D))
    return rows
def fifteen(K,F):
    rows=parity_rows(F,3,False)
    se=[(dict(w),d) for w,d,_,_ in single_edge(K,F)]
    wr=grouped(K,F,3,1,[1]); s13=[(dict(w),d) for w,d in wr[6:12]]  # rank 1 vs 3
    for rs,hi in((se,2),(s13,3)):
        w,d=rs[0]; m=min(w[T] for T in F if len(T)==1)
        for T in F:
            if len(T)==1:w[T]-=m
            if len(T)==hi:w[T]+=m
    return rows+se+s13
def check(F,rows,h):
    bad=None
    for w,d in rows:
        for T in F:
            if w[T]<0 or w[T]>d: return ('range',T,w[T],d)
    S={T:set(T) for T in F}
    for a,b in itertools.combinations(F,2):
        inc=S[a]<S[b] or S[b]<S[a]
        ok=all(w[a]+w[b]<=d for w,d in rows)
        if ok!=inc: return ('pair',a,b,inc)
    for T in F:
        if True:
            subs=[t for r in range(1,len(T)+1) for t in itertools.combinations(T,r)]
            for ch in itertools.permutations(T):
                c=[tuple(sorted(ch[:i+1],key=len)) for i in range(len(T))]
                for w,d in rows:
                    if sum(w[x] for x in c)>d: return('chain',c)
    return None
def test(fac,verbose=False):
    K=faces_of(fac);h=max(map(len,K));F=flags(K); res={}
    if h>=2:
        q=max(1,h-1)
        r=parity_rows(F,h)+grouped(K,F,h,h-1 if h>1 else 1,[a for a in range(1,h-1)])
        # the prose: two tests per colour for every lower rank p<=h-2
        res['compact']=(len(r),check(F,r,h))
        for q in range(1,h):
            r=grouped(K,F,h,q,range(1,h)); res['group%d'%q]=(len(r),check(F,r,h))
    if h==3:
        r=quad(K,F);res['quad']=(len(r),check(F,r,h),max(d for w,d in r),(len(K)+2)**2)
        r=fifteen(K,F);res['fifteen']=(len(r),check(F,r,h),max(d for w,d in r))
        r=[x[:2] for x in single_edge(K,F)]+grouped(K,F,3,1,[1,2])[6:]
        res['seventeen']=(len(r),check(F,r,h),max(d for w,d in r))
    return res
if __name__=='__main__':
    P=[(1,2,3)],[(1,2,3),(4,)],[(1,2,3),(3,4)],[(1,2,3),(4,5)],[(1,2)],[(1,2),(3,)],[(1,2,3),(1,2,4)],[(1,2,3,4)],[(1,2,3,4),(5,)],[(1,2,3,4),(4,5,6)],[(1,2,3),(4,5,6)]
    for f in P: print(f,test(f))
    random.seed(2); n=0
    for _ in range(150):
        v=random.randint(3,6); fac=[tuple(random.sample(range(1,v+1),random.choice([1,2,3,3]))) for _ in range(random.randint(1,5))]
        for k,x in test(fac).items():
            n+=1
            if x[1]: print('BAD',fac,k,x); 
    print('tested',n)
