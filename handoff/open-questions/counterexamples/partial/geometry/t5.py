import sys, time, random; sys.path.insert(0,'handoff/open-questions/counterexamples/partial/geometry')
from crossbar import *
random.seed(int(sys.argv[1])); mode=sys.argv[2]; budget=float(sys.argv[3])
def rq(lo,hi,den=24):
    # random rational strictly between lo and hi
    a=int(lo*den)+1; b=int(hi*den)-1 if (hi*den)==int(hi*den) else int(hi*den)
    if hi*den!=int(hi*den): b=int(hi*den)
    if a>b: return (lo+hi)/2
    return Fr(random.randint(a,b),den)
T=time.time(); cnt=bad=0; hist={}
while time.time()-T<budget:
    na=random.choice([2,2,3,3])
    axes=[]
    for _ in range(na):
        if random.random()<0.35: axes.append(('circle',random.choice([2,2,3])))
        else: axes.append(('line',random.choice([1,2,2,3])))
    # pivots per axis cell
    piv=[]
    for k,m in axes:
        piv.append([Fr(j)+rq(Fr(0),Fr(1)) if mode!='mid' else Fr(j)+Fr(1,2) for j in range(m)])
    def pv(a,j):
        k,m=axes[a]
        if k=='circle': return piv[a][j%m] if j>=0 else piv[a][j%m]-m
        return piv[a][j] if 0<=j<m else None
    pats=[]
    for _ in range(random.randint(1,5)):
        sz=random.randint(1,na); A=random.sample(range(na),sz)
        qs={}; iv={}
        for a in A:
            k,m=axes[a]; q=random.randrange(m+1) if k=='line' else random.randrange(m)
            qs[a]=q
            lo=pv(a,q-1); hi=pv(a,q)
            # J(q) = [lo,hi] (box end if missing). choose l in [q-1, lo) and r in (hi, q+1]
            if mode=='mid':
                al=random.choice([Fr(1,2),Fr(13,24),Fr(3,4),Fr(1)]) if mode=='mid' else None
                iv[a]=(Fr(q)-al,Fr(q)+al)
                continue
            if lo is None: l=Fr(q)-random.choice([Fr(1),Fr(1,2),Fr(1,4)])
            else:
                l=random.choice([Fr(q-1), rq(Fr(q-1),lo), lo]) if mode=='edge' else random.choice([Fr(q-1), rq(Fr(q-1),lo)])
            if hi is None: r=Fr(q)+random.choice([Fr(1),Fr(1,2),Fr(1,4)])
            else:
                r=random.choice([Fr(q+1), rq(hi,Fr(q+1)), hi]) if mode=='edge' else random.choice([Fr(q+1), rq(hi,Fr(q+1))])
            iv[a]=(l,r)
        pats.append((qs,iv))
    f,c=continuous(axes,pats); g,k=grid(axes,pats)
    x,y=betti(f,c),betti(g,k); cnt+=1
    hist[str(y)]=hist.get(str(y),0)+1
    # does the instance satisfy the hypotheses? (mid mode with alpha 1/2 or edge mode with l==pivot may not)
    if x!=y:
        bad+=1
        if bad<=5: print('MISMATCH',axes,pats,x,y,flush=True)
print(mode,'cases',cnt,'mismatches',bad,hist)
