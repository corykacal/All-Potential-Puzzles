"""Second method for the three obstructions: no SAT solver. For every choice of arrival axes, collect for every axis the
possible side patterns of all orders that respect the arrival rule, then combine the three axes."""
import itertools,sys
def straight(n,arcs,general=False):
    R=range(n); out=[[j for i,j in arcs if i==v] for v in R]; ins=[[i for i,j in arcs if j==v] for v in R]
    # arrival axis per arc, constant at a pad unless general
    pads=[[(w,)*len(ins[v]) for w in range(3)] if not general or len(out[v])==3 else list(itertools.product(range(3),repeat=len(ins[v]))) or [()] for v in R]
    perms=list(itertools.permutations(R)); cnt=0
    for ch in itertools.product(*pads):
        fin={(i,v):ch[v][k] for v in R for k,i in enumerate(ins[v])}
        if general: arr=[set(ch[v]) for v in R]
        else: arr=[{ch[v][0]} if ch[v] else set() for v in R]
        opt={(i,j):[u for u in range(3) if u not in arr[i] and u!=fin[i,j]] for i,j in arcs}
        if any(not o for o in opt.values()): continue
        pats=[]
        for w in range(3):
            use=[e for e in arcs if w in opt[e]]; s=set()
            for p in perms:
                if all(len({p[i]<p[v] for i in ins[v] if fin[i,v]==w})<=1 for v in R): s.add(tuple(p[j]>p[i] for i,j in use))
            pats.append([dict(zip(use,x)) for x in s])
        for tr in itertools.product(*pats):
            ok=True
            for i in R:
                es=[(i,j) for j in out[i]]
                if not any(len({(u,tr[u][e]) for e,u in zip(es,us)})==len(es) for us in itertools.product(*[opt[e] for e in es])): ok=False;break
            if ok: return True
    return False
if __name__=="__main__":
    tri=[(i,j) for i in range(3) for j in range(3) if i!=j]
    print('triangle with a common exit',straight(4,tri+[(i,3) for i in range(3)]), 'any arrival axes at the exit',straight(4,tri+[(i,3) for i in range(3)],True))
    print('triangle without exit',straight(3,tri))
    print('five pads +1 +2 +3',straight(5,[(i,(i+d)%5) for i in range(5) for d in (1,2,3)]))
    perm=[1,2,0,4,3]; print('five pads, second',straight(5,[(i,j) for i in range(5) for j in range(5) if i!=j and perm[i]!=j]))
    print('five pads less one arc',straight(5,[(i,(i+d)%5) for i in range(5) for d in (1,2,3)][1:]))
