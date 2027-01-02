import json,sys,itertools
from collections import Counter
P=[json.loads(l) for l in open(sys.argv[1])]; TH=int(sys.argv[2]) if len(sys.argv)>2 else 8
def images(h):
    out=[]
    for p in itertools.permutations(range(3)):
        odd=sum(p[a]>p[b] for a in range(3) for b in range(a+1,3))%2
        solid=[]
        for g in h["solid"]:
            s=0
            for q in range(6):
                if g>>q&1: s|=1<<((2*p[0]-q if odd else q+2*p[0])%6)
            solid.append(s)
        teeth=[]
        for t in h["teeth"]:
            u=[0]*3
            for j in range(3): u[p[j]]=t[j]
            teeth.append(u)
        out.append((solid,teeth))
    return out
def bits(x): 
    s,t=x; v=0
    for i in range(4):
        v=v<<6|s[i]
        for j in range(3): v=v<<3|t[i][j]
    return v
I=[[bits(x) for x in images(p["h"])] for p in P]
n=len(P); par=list(range(n))
def f(x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
D=[]
for a in range(n):
    for b in range(a):
        d=min(bin(I[a][0]^y).count("1") for y in I[b]); D.append(d)
        if d<=TH: par[f(a)]=f(b)
D.sort(); C=Counter(f(i) for i in range(n)); print("puzzles",n,"identical pairs",sum(d==0 for d in D),"min",D[0],"5%",D[len(D)//20],"median",D[len(D)//2],"clusters at",TH,":",len(C),"largest",sorted(C.values(),reverse=True)[:12])
for r,c in C.most_common(5):
    m=[P[i] for i in range(n) if f(i)==r]; print(" size",c,"e.g.",m[0]["h"],m[0]["d"],"floors",Counter(tuple(x["mn"]) for x in m).most_common(3))
