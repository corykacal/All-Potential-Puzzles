# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# Whole-cell model of the punched card tray, every placement of every part tried.
import itertools, random, sys, time
from collections import deque
def joined(C):
    C=set(C); 
    if not C: return False
    s=[next(iter(C))]; seen=set(s)
    while s:
        x,y,z=s.pop()
        for d in ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
            c=(x+d[0],y+d[1],z+d[2])
            if c in C and c not in seen: seen.add(c); s.append(c)
    return len(seen)==len(C)
def tray(n,m,rules,on):
    M=max(m) if m else 1; E=len(rules); row=[4*M*i+2*M for i in range(n)]; R=3*E+1; top=4*M*n
    def pocket(j,i,d):
        who,low,ok=rules[j]
        return 2*low<=d<=2*low+2 if i==who else d%2==0 and d//2 in ok[i]
    sl=[]
    for i in range(n):
        C=set()
        for d in range(-1,2*m[i]):
            for x in range(-1-i,R+n-i+1):
                j,r=divmod(x,3)
                if not(0<=j<E and r<2 and pocket(j,i,d)): C.add((x,row[i]-d,0))
            if d%2:
                for x in range(0,R+1):
                    j,r=divmod(x,3)
                    if not(j<E and r==0 and rules[j][0]==i and d==2*rules[j][1]+1): C.add((x,row[i]-d,1))
        sl.append(C)
    bar={(0,y,2) for y in range(-1,top+1)}|{(0,-1,0),(0,-1,1)}
    for i in range(n): bar|={(0,row[i],1),(0,row[i],0),(1,row[i],0)}
    L,H=-1-n,R+1+n
    card={(x,-2,0) for x in range(L,H+1)}|{(x,-1,0) for x in range(L,H+1) if not(x%3==0 and 0<=x//3<E and on[x//3])}
    room={(x,y,0) for x in range(L,H+1) for y in(-2,-1)}|{(x,y,z) for x in range(0,R+1) for y in range(-1,top+1) for z in(1,2,3)}
    for i in range(n): room|={(x,y,0) for x in range(-1-i,R+n-i+1) for y in range(row[i]-2*m[i]+1,row[i]+2*m[i])}
    N=max(max(map(abs,c)) for c in room)+1
    walls={c for c in itertools.product(range(-N,N+1),repeat=3) if c not in room} if N<22 else None
    return sl+[bar,card],room,walls
def places(C,room):
    c0=next(iter(C)); out=[]
    for r in room:
        t=(r[0]-c0[0],r[1]-c0[1],r[2]-c0[2])
        if all((x+t[0],y+t[1],z+t[2]) in room for x,y,z in C): out.append(t)
    return out
def run(n,m,rules,on):
    parts,room,walls=tray(n,m,rules,on)
    assert all(joined(p) for p in parts),"piece"
    if walls is not None:
        assert joined(walls) and joined([c for c in walls if c[2]<=0]) and joined([c for c in walls if c[2]>=1]),"walls"
    pl=[places(p,room) for p in parts]
    legal=[]
    sh=[[frozenset((x+t[0],y+t[1],z+t[2]) for x,y,z in p) for t in q] for p,q in zip(parts,pl)]
    def rec(k,used,a):
        if k==len(parts): legal.append(tuple(a)); return
        for t,s in zip(pl[k],sh[k]):
            if not(s&used): rec(k+1,used|s,a+[t])
    rec(0,frozenset(),[])
    S=set(legal)
    read=lambda a:tuple(a[i][1]//2 for i in range(n))
    pos=set(itertools.product(*[range(k) for k in m]))
    assert {read(a) for a in legal}==pos,"positions"
    moves=set()
    for j,(who,low,ok) in enumerate(rules):
        if on[j]:
            for x in pos:
                if x[who]==low and all(i==who or x[i] in ok[i] for i in range(n)):
                    y=tuple(v+1 if i==who else v for i,v in enumerate(x)); moves|={(x,y),(y,x)}
    hidden={a:[] for a in legal}; seen=set()
    for a in legal:
        for axis in range(3):
            for s in(1,-1):
                opts=[]
                for g in range(1,1<<len(parts)):
                    b=tuple(tuple(v+(s if c==axis else 0) for c,v in enumerate(t)) if g>>k&1 else t for k,t in enumerate(a))
                    if b in S:
                        if read(b)==read(a): hidden[a].append(b)
                        else: seen.add((read(a),read(b)))
    assert seen==moves,("moves",seen^moves)
    # every reading is one hidden class
    cls={}; c=0
    for a in legal:
        if a in cls: continue
        q=[a]; cls[a]=c
        while q:
            u=q.pop()
            for v in hidden[u]:
                if v not in cls: cls[v]=c; q.append(v)
        c+=1
    assert c==len(pos),("classes",c,len(pos))
    return len(legal)
random.seed(5); t=time.time(); k=0
while time.time()-t<40:
    n=random.choice([0,1,1,2,2,2,3]); m=tuple(random.choice([1,2,3] if n<3 else [1,2]) for _ in range(n)); rules=[]
    if any(v>1 for v in m):
        for _ in range(random.randint(0,4 if n<3 else 3)):
            who=random.choice([i for i in range(n) if m[i]>1]); rules.append((who,random.randrange(m[who]-1),[{v for v in range(m[i]) if random.random()<.6} for i in range(n)]))
    on=[random.random()<.7 for _ in rules]
    run(n,m,rules,on); k+=1
print("trays tried",k,"all agree",round(time.time()-t,1),"s")
