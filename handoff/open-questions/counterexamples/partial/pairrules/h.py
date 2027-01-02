from pr import *
import random,time,math
random.seed(11)
import contextlib,io
src=open('g2.py').read().split("ok=0\nfor Y")[0];exec(src)
ring_=['000','100','110','111','011','001']
base5=[tuple(map(int,a+w)) for a in('00','10','01') for i,w in enumerate(ring_) if not(a=='10' and i>2) and not(a=='01' and i==1)]+[(1,1,1,1,0)]
sq=[c for c in cubes_of(base5) if len(c)==4]
def rg(c): return sorted({ring_.index(''.join(map(str,v[2:]))) for v in c})
order=sorted([c for c in sq if all(v[1]==0 for v in c)],key=rg)+[c for c in sq if len(rg(c))==1]+sorted([c for c in sq if all(v[0]==0 for v in c)],key=lambda c:min((x-2)%6 for x in rg(c)))
e=[(i,(i+1)%7) for i in range(7)]
print('ring example',len(base5),len(order),'good',trial(7,[tuple(sorted(x)) for x in e],order),'b1',rb1(base5)[2])
# bridge rule: search for an exact machine with one hidden part and few loops
A,B,C,D='01100','00101','00011','01010'
base=[A,'01101',B,'01110','01111','00111',D,'01011',C,'10101','10100','10000','10010','11010']
X=[A,'01101',B,'10101','10100','10000','10010','11010',D,'01011',C];Yy=[A,'01110',D,'11010','10010','10000','10100','10101',B,'00111',C]
R=[tuple(map(int,r)) for r in [b+'00' for b in base]+[b+'10' for b in X]+[b+'01' for b in Yy]+[A+'11',C+'11']]
CB=cubes_of(R);mx=sorted([c for c in CB if not any(c<d for d in CB)],key=sorted);ed=[c for c in CB if len(c)==2]
def ex(F,e):
    for c in CB:
        W=[y for y in range(len(F)) if c<=F[y]]
        if len(c)<=2 and not W: return False
        if len(c)==1 and comps(W,lambda v:[a if b==v else b for a,b in e if v in(a,b) and (a if b==v else b) in W])[0]!=1: return False
    return True
best=99;T=time.time();n=0
while time.time()-T<80:
    F=list(mx)+[random.choice(mx) for _ in range(random.choice((0,0,0,1,2,3)))];random.shuffle(F);Y=len(F)
    pairs=[(i,j) for i,j in combinations(range(Y),2) if F[i]&F[j]]
    e=set(pairs)
    for p in sorted(pairs,key=lambda p:(len(F[p[0]]&F[p[1]]),random.random())):
        e.discard(p)
        if not ex(F,e): e.add(p)
    m=gm(R,Y,sorted(e),F);assert exact(m,R);b=mb1(m)[2][0];n+=1;best=min(best,b)
print('bridge rule, pruned exact machines',n,'places at least',len(mx),'fewest loops',best,'loops of the rule',rb1(R)[2])
# unwinding: cost family
def reduce_(play,bad):   # play: list of (part, low end, dir); bad set of (x,y)
    def ind(s,t):
        if s[0]==t[0]: return False
        if s[0]==1: s,t=t,s
        return not any((s[1]+a,t[1]+b) in bad for a in(0,1) for b in(0,1))
    o=[];cmpn=0
    for s in reversed(play):
        k=0
        while k<len(o) and ind(s,o[k]): k+=1;cmpn+=1
        if k<len(o):
            cmpn+=1
            if o[k]==(s[0],s[1],-s[2]): o.pop(k);continue
        o.insert(0,s)
    return o,cmpn
for n in range(1,8):
    for q in range(1,8):
        play=[(0,a,1) for a in range(n)]+[(1,b,1) for b in range(q)]+[(0,a,-1) for a in reversed(range(n))];L=len(play)
        o,c=reduce_(play,set());assert len(o)==q and c<=L*(L-1)/2
        for x in range(n):
            for y in range(1,q):
                o,c=reduce_(play,{(x,y)});assert len(o)==q+2*(x+1) and c<=L*(L-1)/2
print('family with n up and q up checked to 7,7')
f=lambda L:max([n*(L-2*n-1) for n in range(0,L//2)]+[0])
print('first family L=3n:',[(3*n,n*(n-1),round(.9*n*n,1)) for n in(1,2,9,10)])
print('best family below L^2/10 at L =',[L for L in range(1,400) if 10*f(L)<L*L],'floor((L-1)^2/8) ok',all(f(L)==(L-1)**2//8 for L in range(1,400)))
# prepared version: interval test against the reduction on random straight machines
T=time.time();c=0
while time.time()-T<20:
    n=random.randint(2,4);k=random.randint(2,5);V=list(product(range(k),repeat=n));bad={(i,j,a,b) for i,j in combinations(range(n),2) for a in range(k) for b in range(k) if random.random()<.12}
    leg=lambda p:not any((i,j,p[i],p[j]) in bad for i,j in combinations(range(n),2))
    p=random.choice(V)
    if not leg(p): continue
    st=[[] for _ in range(n)];pos=list(p);word=[];B=lambda i,a,j,b:((i,j,a,b) if i<j else (j,i,b,a)) in bad
    for t in range(60):
        mv=[(i,d) for i in range(n) for d in(-1,1) if 0<=pos[i]+d<k and leg(tuple(pos[:i]+[pos[i]+d]+pos[i+1:]))]
        if not mv: break
        i,d=random.choice(mv);g=min(pos[i],pos[i]+d)
        can=bool(st[i]) and st[i][-1][1:]==(g,-d)
        if can:
            t0=st[i][-1][0]
            for j in range(n):
                if j!=i:
                    after=[s for s in st[j] if s[0]>t0]
                    if after:
                        pl={z for s in after for z in(s[1],s[1]+1)}
                        if any(B(i,a,j,y) for a in(g,g+1) for y in range(min(pl),max(pl)+1)): can=False
        if can: st[i].pop()
        else: st[i].append((t,g,d))
        pos[i]+=d;word.append((i,g,d))
        # independent: cancel by exchanges on the word
        w=[]
        for s in word:
            z=len(w)-1
            while z>=0 and w[z][0]!=s[0] and not any(B(s[0],s[1]+a,w[z][0],w[z][1]+b) for a in(0,1) for b in(0,1)): z-=1
            if z>=0 and w[z]==(s[0],s[1],-s[2]): w.pop(z)
            else: w.append(s)
        assert len(w)==sum(map(len,st))
    c+=1
print('random plays compared with the interval test',c)
