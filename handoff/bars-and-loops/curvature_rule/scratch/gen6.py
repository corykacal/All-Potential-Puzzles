# general double crossing detection on a rule R in the n-cube (walls with trivial group), hill climbing
import sys, random, itertools, time
from spec import npc, walls, euler
from pat import pi1, mul, inv, root_exp, red, component, comps
def zroot(w):
    w=list(red(w)); pre=[]
    while len(w)>1 and w[0]==-w[-1]: pre.append(w[0]); w=w[1:-1]
    L=len(w)
    for p in range(1,L+1):
        if L%p==0 and w[:p]*(L//p)==w:
            return red(tuple(pre)+tuple(w[:p])+inv(tuple(pre))), L//p
def detect(n,R):
    R=set(R); word=pi1(n,R)
    if word is None: return 'notfree'
    if all(w==() for w in word.values()): return None
    w,cnt=walls(n,R)
    pots={}
    for i in range(n):
        for c in range(cnt[i]):
            low=[v for (v,k),x in w.items() if k==i and x==c]
            S=set(low); q0=low[0]; phi={q0:()}; st=[q0]; ok=True
            while st and ok:
                a=st.pop()
                for j in range(n):
                    b=a^(1<<j)
                    if b in S:
                        g=mul(phi[a],word[(a,b)])
                        if b not in phi: phi[b]=g; st.append(b)
                        elif phi[b]!=g: ok=False; break
            pots[(i,c)]=phi if ok else None
    multi=0; res=None
    for i in range(n):
        for j in range(i+1,n):
            p,q=1<<i,1<<j
            sq={}
            for v in R:
                if v&p or v&q: continue
                if v|p in R and v|q in R and v|p|q in R:
                    sq.setdefault((w[(v,i)],w[(v,j)]),set()).add(v)
            for (a,b),S in sq.items():
                cs=comps(n,S)
                if len(cs)<2: continue
                multi+=1
                A,B=pots[(i,a)],pots[(j,b)]
                if A is None or B is None: continue
                g=[mul(A[min(c)],inv(B[min(c)])) for c in cs]; G=set(g)
                for x in g:
                    for y in g:
                        if x==y: continue
                        t=zroot(mul(y,inv(x)))
                        if t and t[1]>1:
                            z,m=t; u=x
                            for s in range(1,m):
                                u=mul(z,u)
                                if u not in G: return ('FOUND',(i,a),(j,b),[sorted(c) for c in cs],g,m)
    return ('none',multi)
def repair(n,R,rng,tries=80):
    for _ in range(tries):
        bad=None; L=list(R); rng.shuffle(L)
        for v in L:
            nb=[i for i in range(n) if v^(1<<i) in R]
            for i,j,k in itertools.combinations(nb,3):
                a,b,c=1<<i,1<<j,1<<k
                if v^a^b in R and v^a^c in R and v^b^c in R and v^a^b^c not in R: bad=(v,a,b,c); break
            if bad: break
        if not bad: return R
        v,a,b,c=bad
        if rng.random()<.4: R.add(v^a^b^c)
        else: R.discard(rng.choice([v,v^a,v^b,v^c,v^a^b,v^a^c,v^b^c]))
    return None
if __name__=='__main__':
    n=int(sys.argv[1]); rng=random.Random(int(sys.argv[2])); T=float(sys.argv[3]); N=1<<n; t=time.time()
    it=0; loops=0; best=0
    while time.time()-t<T:
        # restart
        p=rng.uniform(.3,.7); cur=repair(n,{v for v in range(N) if rng.random()<p},rng,300)
        if not cur: continue
        sc=-1
        for step in range(150):
            if time.time()-t>T: break
            R=set(cur)
            for _ in range(rng.choice([1,2,3,4,6])):
                v=rng.randrange(N)
                R.discard(v) if v in R else R.add(v)
            R=repair(n,R,rng)
            if not R: continue
            C=max((component(n,R,v) for v in R),key=len)
            it+=1
            r=detect(n,C)
            if r is None: s=0
            elif r=='notfree': s=1
            elif r[0]=='FOUND': print('FOUND',n,len(C),euler(n,C),sorted(C),r,flush=True); sys.exit()
            else: s=1+r[1]
            if s>=sc: sc=s; cur=R
            best=max(best,s)
    print('n',n,'rules tried',it,'best multi crossing count',best)
