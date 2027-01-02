import functools,time,math
from fractions import Fraction
F=[0,1]
while len(F)<60:F.append(F[-1]+F[-2])
# exact set of counts reachable: layers of states (weight,count). Merging equal weights only helps maxima, but exact counts need all machines.
def maxcount(d):
    # centred-free: best count over ANY cells choice, DP over dict weight->count with pareto by full enumeration of cell subsets
    res={}
    cur={((0,1),):0}
    for i in range(1,d+1):
        nx={}
        for st,h in cur.items():
            c={}
            for w,n in st:
                c[w]=c.get(w,0)+n;c[w+1]=c.get(w+1,0)+n
            it=sorted(c.items())
            if i==d:
                for w,n in it: res[h]=max(res.get(h,0),n)
                continue
            m=len(it)
            for mask in range(1,1<<m):
                k=bin(mask).count('1'); hh=h+k-1
                if hh>=d: continue
                s=tuple(it[j] for j in range(m) if mask>>j&1); b=s[0][0]
                s=tuple((w-b,n) for w,n in s)
                if nx.get(s,99)>hh: nx[s]=hh
        cur=nx
    out=[];b=0
    for h in range(d): b=max(b,res.get(h,0)); out.append(b)
    return out
def C(d,h):
    if h==0:return 1
    b=min(h,d-h);return 2**(b-1)*F[h-b+3]
t=time.time()
for d in range(1,11):
    m=maxcount(d); print(d,m==[C(d,h) for h in range(d)],m,round(time.time()-t,1),flush=True)
    if time.time()-t>60:break
# exact counts achievable with nondeterministic layered machines, overhead h, prime test
def exact(d,h):
    # state multiset (rel weight,count); edges: each child (weight w) picks nonempty subset of parents of weight w or w-1, distinct words need disjoint words: count words distinct so
    # children of same weight may share words; restrict to deterministic choice for reachability, and words sets disjoint -> sums
    cur={((0,1),):{0}}
    cur={(((0,1),),0)}
    fin=set()
    for i in range(1,d+1):
        nx=set()
        for st,o in cur:
            # each parent sends its 0-edge to one child of weight w or nowhere, 1-edge likewise (deterministic)
            ed={}
            for w,n in st: ed.setdefault(w,[]).append(n); ed.setdefault(w+1,[]).append(n)
            if i==d:
                for w,l in ed.items():
                    for mk in range(1,1<<len(l)): fin.add(sum(l[j] for j in range(len(l)) if mk>>j&1))
                continue
            opts=[]
            for w,l in ed.items():
                # partitions of subsets of l
                parts={()}
                for n in l:
                    q=set(parts)
                    for p in parts:
                        q.add(tuple(sorted(p+(n,))))
                        for j in range(len(p)): q.add(tuple(sorted(p[:j]+(p[j]+n,)+p[j+1:])))
                    parts={p for p in q if len(p)<=h-o+1}
                opts.append((w,parts))
            acc=[((),0)]
            for w,parts in opts:
                acc=[(s+tuple((w,n) for n in p),k+len(p)) for s,k in acc for p in parts if k+len(p)<=h-o+1]
            for s,k in acc:
                if k==0: continue
                s=tuple(sorted(s)); b=s[0][0]; s=tuple((w-b,n) for w,n in s); nx.add((s,o+k-1))
        # dominance: same state with less overhead keeps everything
        bb={}
        for s,o in nx: bb[s]=min(bb.get(s,99),o)
        cur=set(bb.items())
        if len(cur)>1500000: return None
    return fin
def stern(h):
    r=[1,1]
    for _ in range(h): r=[x for a,b in zip(r,r[1:]) for x in (a,a+b)]+[1]
    return set(r)
def prime(p): return p>1 and all(p%q for q in range(2,int(p**.5)+1))
for h in range(3,9):
    for d in range(h+1,11):
        if time.time()-t>230: break
        e=exact(d,h)
        if e is None: print(h,d,'too many');continue
        lo=Fraction(F[h+3],2); P=[p for p in range(2,2**d) if prime(p) and p>lo]
        bad=[p for p in P if (p in e)!=(p in stern(h))]
        print('h',h,'d',d,'max',max(e),'primes above',float(lo),'found',[p for p in P if p in e],'mismatch',bad,round(time.time()-t),flush=True)
