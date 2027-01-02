from tok import *
import time
def build(start,moves,goal):
    ids={start:0}; order=[start]; succ=[]
    for p in order:
        r=[]
        for q in moves(p):
            if q not in ids: ids[q]=len(order); order.append(q)
            r.append(ids[q])
        succ.append(r)
    return canon(succ,[int(goal(p)) for p in order],0),len(order)
def rings(n):
    def mv(p):
        yield (1-p[0],)+p[1:]
        for i in range(1,n):
            if p[i-1] and not any(p[:i-1]): yield p[:i]+(1-p[i],)+p[i+1:]
    return build((1,)*n,mv,lambda p:not any(p))
def hanoi(n,ok=lambda a,b:True,pegs=3):
    def mv(p):
        for i in range(n):
            if p[i] in p[:i]: continue
            for b in range(pegs):
                if b!=p[i] and b not in p[:i] and ok(p[i],b): yield p[:i]+(b,)+p[i+1:]
    return build((0,)*n,mv,lambda p:all(x==pegs-1 for x in p))
def slide(r,c,start=None):
    N=r*c; G=tuple(range(1,N))+(0,)
    def mv(p):
        z=p.index(0); y,x=divmod(z,c)
        for dy,dx in((0,1),(1,0),(0,-1),(-1,0)):
            a,b=y+dy,x+dx
            if 0<=a<r and 0<=b<c:
                q=list(p); q[z],q[a*c+b]=q[a*c+b],0; yield tuple(q)
    # a farthest start
    s=G; seen={G}; F=[G]
    while F: s=F[-1]; F=[q for p in F for q in mv(p) if q not in seen and not seen.add(q)]
    return build(s,mv,lambda p:p==G)
def river():
    def safe(s): return not((s[1]==s[2]!=s[0]) or (s[2]==s[3]!=s[0]))
    def mv(s):
        for i in range(4):
            if s[i]==s[0]:
                t=list(s); t[0]=1-s[0]
                if i: t[i]=1-s[i]
                if safe(t): yield tuple(t)
    return build((0,)*4,mv,lambda s:all(s))
def rep(name,x):
    t,N=x; a=time.time(); f=factors(t)
    print(name,"positions",N,"fair form",len(t[0]),"length",dist(t),"factors",None if f is None else len(f), None if f is None else sorted({(len(q[0]),dist(q)) for q in f}),f"{time.time()-a:.1f}s",flush=True)
for n in range(1,8): rep(f"rings {n}",rings(n))
for n in range(1,6): rep(f"hanoi {n}",hanoi(n))
for n in range(1,5): rep(f"linear hanoi {n}",hanoi(n,lambda a,b:abs(a-b)==1))
for n in range(1,5): rep(f"one-way cyclic hanoi {n}",hanoi(n,lambda a,b:(b-a)%3==1))
for n in range(1,4): rep(f"four pegs {n}",hanoi(n,pegs=4))
rep("slide 2x2",slide(2,2)); rep("slide 2x3",slide(2,3)); rep("wolf goat cabbage",river())
