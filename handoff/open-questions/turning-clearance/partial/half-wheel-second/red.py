import random, sys
from fam import *
def machine(rules, target):
    """rules[j]: list of terms, a term maps other bits to values. target: dict bit->value tested at the gate."""
    n=len(rules); nb=n+2
    def click(b): return [A-frozenset(b.get(j, ())) for j in range(nb)]
    need={0: {1,2}, 1: {0,1}}
    free=[[c for t in r for c in (click({j: {1}}), click({k: need[v] for k, v in t.items()}))] for j, r in enumerate(rules)]
    free.append([click({n: {0}}), click({n+1: {0}})])
    free.append([click({}), click({n: {0,2}, n+1: {0,2}, **{k: need[v] for k, v in target.items()}})])
    return Board(2, free, [True]*(n+1)+[False])
def reach(rules, x):
    todo=[x]; seen={x}
    for s in todo:
        for j, r in enumerate(rules):
            if any(all(s[k]==v for k, v in t.items()) for t in r):
                y=s[:j]+(1-s[j],)+s[j+1:]
                if y not in seen: seen.add(y); todo.append(y)
    return seen
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); c={}
    for it in range(int(sys.argv[2])):
        n=rng.choice([2,3,3,4]); rules=[]
        for j in range(n):
            o=[k for k in range(n) if k!=j]
            rules.append([{k: rng.randint(0,1) for k in rng.sample(o, rng.randint(1,len(o)))} for _ in range(rng.choice([1,1,2] if n<4 else [1]))])
        x=tuple(rng.randint(0,1) for _ in range(n)); tg={rng.randrange(n): rng.randint(0,1)}
        if rng.random()<.5: tg[rng.randrange(n)]=rng.randint(0,1)
        R=reach(rules, x); yes=any(all(s[k]==v for k, v in tg.items()) for s in R)
        b=machine(rules, tg); s=((0,)*(n+2), tuple(2*v for v in x)+(2,2), 1); assert b.fall(*s)==s[1]
        for lag in (False, True):
            D=b.bfs(s, lag); E=b.half().bfs(s, lag)
            E={(tuple(p//2 for p in q), h, g): d for (q, h, g), d in E.items() if all(p%2==0 for p in q)}
            new=set(E)-set(D); assert not set(D)-set(E)
            assert all(a[0][-1]==1 for a in new); assert bool(new)==yes and not any(a[0][-1]==1 for a in D)
            bits={tuple(v//2 for v in h[:n]) for _, h, _ in D}; assert bits==R
            c[yes, lag]=c.get((yes, lag), 0)+1
    print(c)
