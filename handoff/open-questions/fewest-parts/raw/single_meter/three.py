"""Experiment: linear height diagrams with up to 3 holes per section, random slopes. Count classes of labels by bounded search."""
import sys
from random import Random
sys.path.insert(0,'raw/single_meter/lab')
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==-x:o.pop()
        else:o.append(x)
    return tuple(o)
inv=lambda w: tuple(-x for x in reversed(w))
def circles(n):      # boundary words of sphere with n circles, product 1
    r=n-1
    return [(i,) for i in range(1,n)]+[inv(tuple(range(1,n)))]
def braid(c,rng,k):
    c=list(c)
    for _ in range(k):
        if len(c)<2: break
        i=rng.randrange(len(c)-1)
        a,b=c[i],c[i+1]
        if rng.random()<.5: c[i],c[i+1]=red(a+b+inv(a)),a
        else: c[i],c[i+1]=b,red(inv(b)+a+b)
    return c
def inclusion(ne,nv,rng,k):
    """images of the ne circles of E in F(nv-1)."""
    c=braid(circles(nv),rng,k)
    cuts=sorted(rng.randint(0,nv) for _ in range(ne-1))
    cuts=[0]+cuts+[nv]
    im=[red(sum(c[a:b],())) for a,b in zip(cuts,cuts[1:])]
    return im
def homeo(ne,rng,k):
    """words: new circles of E in terms of free gens of E"""
    return braid(circles(ne),rng,k)
def subst(w,im):
    return red(sum((im[x-1] if x>0 else inv(im[-x-1]) for x in w),()))
def edge(nu,nv,rng):
    ne=rng.randint(1,5)
    k=rng.randint(0,2)
    low=inclusion(ne,nu,rng,rng.randint(0,2)); high=inclusion(ne,nv,rng,rng.randint(0,2))
    # twist relative identification
    h=homeo(ne,rng,k)          # E gens e_i ; circles of second marking = h words in e
    # need map e_i -> F(v) such that h-circles go to `high`. Use inverse braid: instead mark low by h and high std
    lowmap=low[:-1]; 
    # generators g_i := h_i ; image low = subst(h_i, low), image high = high_i
    return ne,[ (subst(h[i],low[:-1]), high[i]) for i in range(ne-1)]
class Chain:
    def __init__(s,rng):
        s.n=rng.choice([2,2,3]); s.c=[rng.randint(1,4) for _ in range(s.n)]
        s.e=[edge(s.c[i],s.c[i+1],rng) for i in range(s.n-1)]
        s.s=rng.randrange(s.n); s.t=rng.randrange(s.n)
        s.L=abs(s.s-s.t)+rng.choice([0,2,2])
    def walks(s):
        st=[(s.s,(s.s,))]
        while st:
            v,w=st.pop()
            if v==s.t: yield w
            if len(w)<=s.L:
                for u in(v-1,v+1):
                    if 0<=u<s.n: st.append((u,w+(u,)))
def words(rank,b):
    out=[[()]]
    for _ in range(b):
        out.append([w+(x,) for w in out[-1] for d in range(1,rank+1) for x in(d,-d) if not w or w[-1]!=-x])
    return out
def fill(ranks,b):
    if not ranks: yield (); return
    for l,ws in enumerate(words(ranks[0],b)):
        for w in ws:
            for r in fill(ranks[1:],b-l): yield (w,)+r
def classes(ch,b,lens):
    par={}
    for w in ch.walks():
        for l in fill([ch.c[v]-1 for v in w],b): par[w,l]=(w,l)
    def find(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for (w,l) in list(par):
        for j in range(len(w)-1):
            u,v=w[j],w[j+1]
            for a,bb in ch.e[min(u,v)][1]:
                p,q=(a,bb) if u<v else (bb,a)
                n=list(l); n[j]=red(l[j]+p); n[j+1]=red(inv(q)+l[j+1]); y=(w,tuple(n))
                if y in par: par[find(y)]=find((w,l))
            if j+2<len(w) and w[j+2]==u and not l[j+1]:
                y=(w[:j+1]+w[j+3:], l[:j]+(red(l[j]+l[j+2]),)+l[j+3:])
                if y in par: par[find(y)]=find((w,l))
    return [len({find(x) for x in par if sum(map(len,x[1]))<=k}) for k in lens], len(par)
if __name__=="__main__":
    import collections,time
    rng=Random(int(sys.argv[1])); N=int(sys.argv[2]); tally=collections.Counter(); t0=time.time()
    for i in range(N):
        ch=Chain(rng); ws=list(ch.walks())
        if not ws or max(ch.c)<4: continue
        r=max(sum(ch.c[v]-1 for v in w) for w in ws); m=max(map(len,ws))
        b=6 if r<=2 else 5 if r<=4 else 4 if r<=7 else 3
        res,size=classes(ch,b,(1,2))
        kind='one' if res[1]==1 else 'grow' if res[1]>res[0] else 'CONST'
        tally[kind]+=1
        if kind=='CONST': print(i,res,size,b,ch.c,ch.e,ch.s,ch.t,ch.L,flush=True)
    print(tally,round(time.time()-t0))
