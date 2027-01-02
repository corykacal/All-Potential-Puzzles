# SAT search with a forced Moebius band: part 0 contains a tripod (centre o, arms k), part 1 contains a hexagon.
import sys, time
from gsat import *
def find_tripod(g):
    n,e=g; adj={i:[] for i in range(n)}
    for a,b in e: adj[a].append(b); adj[b].append(a)
    for o in range(n):
        if len(adj[o])>=3: return o,adj[o][:3]
def find_hex(g):
    n,e=g; adj={i:[] for i in range(n)}
    for a,b in e: adj[a].append(b); adj[b].append(a)
    def rec(p):
        if len(p)==6: return p if p[0] in adj[p[-1]] else None
        for y in adj[p[-1]]:
            if y not in p:
                r=rec(p+[y])
                if r: return r
    for s in range(n):
        r=rec([s])
        if r: return r
def main(names,T,seed,solver='glucose4',minb=0):
    m=M(names,seed,solver)
    o,arms=find_tripod(m.g[0]); hx=find_hex(m.g[1])
    extra=[]
    rest=(0,)*(m.N-2)
    for t,h in enumerate(hx):
        extra.append([m.L[(o,h)+rest]])
        for k in range(3):
            if t%2==0: extra.append([m.L[(arms[k],h)+rest]])
            else:
                miss=(t//2)%3
                extra.append([m.L[(arms[k],h)+rest]] if k!=miss else [-m.R[0,1,arms[k],h]])
    print(names,'vars',m.cnt,'clauses',len(m.cl),flush=True)
    return m,m.run(T,extra)
if __name__=='__main__':
    names=sys.argv[1].split('/'); T=float(sys.argv[2]); seed=int(sys.argv[3]); solver=sys.argv[4] if len(sys.argv)>4 else 'glucose4'
    m,st=main(names,T,seed,solver); print(len(st),{k:v for k,v in list(st.items())[:20]})
