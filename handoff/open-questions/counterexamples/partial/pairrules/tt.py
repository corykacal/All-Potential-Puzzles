from itertools import *
S=list(product((0,1),repeat=3))  # setting index s = x+2y+4z
def im(R,p,f): 
    o=0
    for s in range(8):
        if R>>s&1:
            v=[(s>>i&1)^f[i] for i in range(3)]; o|=1<<sum(v[i]<<p[i] for i in range(3))
    return o
can=lambda R:min(im(R,p,f) for p in permutations(range(3)) for f in product((0,1),repeat=3))
cl={}
for R in range(256): cl.setdefault(can(R),[]).append(R)
best={}
for l in open('t8.txt'):
    R,sh,c,st,mnb,mxb=l.split();k=can(int(R));tot=sum(map(int,sh))
    best.setdefault(k,{}).setdefault(tot,{}).setdefault(sh,[99,99,-1]); e=best[k][tot][sh];e[0]=min(e[0],int(st));e[1]=min(e[1],int(mnb));e[2]=max(e[2],int(mxb))
for k,v in sorted(cl.items(),key=lambda kv:min(best.get(kv[0],{99:0}))):
    b=best.get(k,{});t=min(b,default=None)
    print([''.join(str(s>>i&1) for i in range(3)) for s in range(8) if k>>s&1],len(v),t,b.get(t))
