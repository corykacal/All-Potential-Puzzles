# antimatroids on n elements up to renaming, and those that obey the law of the last two
import itertools,sys
def antim(n):
    N=(1<<n)-1
    # build down the chain: an antimatroid on n elements = union closed accessible family with full set; grow by brute force over closure of chains
    seen=set()
    chains=[]
    for p in itertools.permutations(range(n)):
        s=0;c=[0]
        for x in p: s|=1<<x;c.append(s)
        chains.append(frozenset(c))
    def close(f):
        f=set(f);todo=list(f)
        while todo:
            x=todo.pop()
            for y in list(f):
                if x|y not in f: f.add(x|y);todo.append(x|y)
        return frozenset(f)
    perms=list(itertools.permutations(range(n)))
    def canon(f):
        best=None
        for p in perms:
            m=0
            for s in f:
                t=0
                for i in range(n):
                    if s>>i&1:t|=1<<p[i]
                m|=1<<t
            if best is None or m<best:best=m
        return best
    c0=close(chains[0]);seen={canon(c0)};todo=[c0]
    while todo:
        f=todo.pop()
        for c in chains:
            if c<=f: continue
            g=close(f|c);k=canon(g)
            if k not in seen:seen.add(k);todo.append(frozenset(s for s in range(1<<n) if k>>s&1))
    return seen
def last_two(k,n):
    N=(1<<n)-1
    for s in range(1<<n):
        if k>>s&1 and bin(s).count("1")==n-2:
            for i in range(n):
                if not s>>i&1 and not k>>(s|1<<i)&1:return False
    return True
def name(k,n):
    return " ".join("".join(str(i+1) for i in range(n) if s>>i&1) for s in sorted((s for s in range(1,1<<n) if k>>s&1),key=lambda s:(bin(s).count("1"),s)))
if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        a=antim(n);b=[k for k in a if last_two(k,n)]
        print(n,len(a),len(b))
        for k in sorted(b): print("  ",name(k,n))
