# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# random search for an induced path of 2^r places in n plates cut out by 3-literal rules
import sys,time,random; sys.path[:0]=[sys.argv[1]]
from emb import closed; from mini import *
r,n,sec,seed=map(int,sys.argv[2:6]); random.seed(seed); L=1<<r; t=time.time(); tried=ok=0;best=None
pc=[bin(i).count('1') for i in range(1<<n)]
def run():
    path=[0]; block=[0]*(1<<n); 
    steps=0
    # randomized dfs with step limit
    stack=[random.sample(range(n),n)]
    used=[0]*(1<<n); used[0]=1
    while stack and steps<20000:
        steps+=1
        if len(path)==L: return path
        if not stack[-1]:
            stack.pop(); x=path.pop(); used[x]=0
            if path:
                y=path[-1]
                for d in range(n): block[y^(1<<d)]-=1
            continue
        d=stack[-1].pop(); x=path[-1]; q=x^(1<<d)
        if used[q] or block[q]: continue
        for e in range(n): block[x^(1<<e)]+=1
        path.append(q); used[q]=1
        o=random.sample(range(n),n); stack.append(o)
    return None
while time.time()-t<sec:
    p=run()
    if not p: continue
    tried+=1
    if not closed(set(p),n): continue
    ok+=1; c=cover(p,n,t=10)
    if best is None or len(c[0])<best[0]: best=(len(c[0]),show(c[0],'abcdefghij'),p)
print(r,n,'paths',tried,'fit',ok,best)
