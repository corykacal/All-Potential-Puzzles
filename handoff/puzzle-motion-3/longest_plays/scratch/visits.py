import sys
sys.path.insert(0,'/home/user/swarm/longest_plays/lab'); sys.path.insert(0,'/home/user/swarm/longest_plays/scratch')
from collections import Counter
from showsa import path
def visits(P,shift=0):
    """number of separate straight visits to each box of blocks {0,1},{2,3},.. (or {0},{1,2},.. with shift)"""
    n=len(P[0]); box=lambda p: tuple((a+shift)//2 for a in p)
    groups={}
    for t,p in enumerate(P): groups.setdefault(box(p),[]).append(t)
    out={}
    for b,ts in groups.items():
        c=1
        for s,t in zip(ts,ts[1:]):
            if t-s!=sum(x!=y for x,y in zip(P[s],P[t])): c+=1
        out[b]=c
    return out
if __name__=="__main__":
    for f in sys.argv[1:]:
        last=None
        for line in open(f):
            if line.startswith('best'): last=line
        P=path(last,4)
        v=visits(P); print(f,len(P)-1,'boxes',len(v),'visits',sum(v.values()),Counter(v.values()))
    best=Counter()
    for line in open('all34.txt'):
        P=[tuple(map(int,w)) for w in line.split(':')[1].split()]
        v=visits(P); best[(len(v),sum(v.values()),max(v.values()))]+=1
    print(best)
