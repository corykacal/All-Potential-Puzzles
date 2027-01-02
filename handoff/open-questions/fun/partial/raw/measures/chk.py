from m import *
import random
random.seed(5)
bad=0;n=0;nog=0
for it in range(3000):
    N=random.randint(4,9); m=defaultdict(list)
    for a in range(N):
        for b in range(N):
            if a!=b and random.random()<0.22:
                m[a].append((b,random.choice('PQR')))
                if random.random()<0.6: m[b].append((a,random.choice('PQR')))
    h={v:random.randint(0,4) for v in range(N)}
    p=P(m,0,[N-1],h,C=25)
    if p.D in (0,INF): continue
    n+=1
    st=p.stages(); sh=[x for _,_,x in st]
    if abs(sum(sh)-1)>1e-9 or min(sh)<-1e-12: bad+=1; print('share',sh)
    # gates by brute force over simple paths
    paths=[]
    def go(v,path):
        if v in p.T: paths.append(path); return
        for w in p.N[v]:
            if w not in path: go(w,path+[w])
    go(0,[0])
    common=set.intersection(*[set(zip(q,q[1:])) for q in paths])
    if common!=set(p.gates()): bad+=1; print('gate')
    if p.gates()!=sorted(p.gates(),key=lambda a:p.e[a[0]]): bad+=1
    # stage order same on all simple solutions
    short=[q for q in paths if len(q)-1==p.D]
    if p.counter()!=min(sum(h[b]>h[a] for a,b in zip(q,q[1:])) for q in short): bad+=1; print('counter')
    # bits by brute force
    tot=0
    for q in short:
        pr=1/len(p.N[0])
        for u,v in zip(q,q[1:-1]): pr/=len(p.c(u,v))
        tot+=pr
    g,_=p.walk(p.D)
    if abs(g-tot)>1e-9: bad+=1; print('bits',g,tot)
print(n,bad)
# simulate W on toy
h=dict(s=3,a=2,b=3,x=1,y=1,t=0)
p=P(und([('s','a','P'),('a','b','Q'),('b','t','P'),('a','x','P'),('x','y','P')]),'s',['t'],h)
def sim(C,R=200000):
    tot=0
    for _ in range(R):
        v='s'
        while v!='t':
            L=p.N[v]; v=random.choices(L,[p.d[v]+25*(p.d[w]<p.d[v])+C*(h[w]<h[v]) for w in L])[0]; tot+=1
    return tot/R
print(sim(0),sim(25))
