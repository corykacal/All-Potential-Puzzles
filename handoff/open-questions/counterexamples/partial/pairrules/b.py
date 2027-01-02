from pr import *
import random, time
random.seed(5)
# 1 never alike with 3,3,4
S3=list(product((0,1),repeat=3)); NA=[v for v in S3 if len(set(v))==2]
off={0:[0],1:[0,1],2:[0,1]};on={0:[1,2],1:[2],2:[2,3]};rd=[[0,1,1],[0,0,1],[0,0,1,1]]
ch=[[(a,b) for a in product(off[i],off[j]) for b in product(on[i],on[j])] for i,j in((0,1),(0,2),(1,2))]
ok=[c for c in product(*ch) if exact(M([(3,path(3)),(3,path(3)),(4,path(4))],{(0,1):set(c[0]),(0,2):set(c[1]),(1,2):set(c[2])},rd),NA)]
print('never alike 3,3,4 with six studs:',len(ok),ok[:1])
# 2 lock without a contact between two inside places, with relay
L=[v for v in S3 if any(v)]
t2=(2,path(2));t3=(3,path(3));r2=[0,1]
m=M([t2,t2,t2,t3,t3,t2],{(0,3):{(0,0)},(0,4):{(0,0)},(1,3):{(0,2)},(2,4):{(0,2)},(3,5):{(1,0)},(4,5):{(1,1)}},[r2]*3)
print('lock with relay exact',exact(m,L),'b1',mb1(m)[0::2],len(m.poses))
# 3 dial with four places
def dial(k,blk): return M([t2,t2,t2,(k,ring(k))],{(i,3):{(0,a) for a in blk[i]} for i in range(3)},[r2]*3)
for k,b in((3,[[0],[1],[2]]),(4,[[0],[1],[2,3]])):
    m=dial(k,b);print('dial',k,exact(m,L),mb1(m)[0::2],len(m.poses))
# 4 random exact machines for the lock with one or two hidden parts on random connected graphs, and 2..3 place switches
def rg(k):
    e=[(random.randrange(i),i) for i in range(1,k)]
    for a,b in combinations(range(k),2):
        if random.random()<.25 and (a,b) not in e: e.append((a,b))
    return (k,e)
from collections import Counter
T=time.time();res=Counter();tries=0
while time.time()-T<100:
    tries+=1
    h=random.choice((1,1,2));tr=[];rd=[]
    for i in range(3):
        k=random.choice((2,2,3,3,4));g=rg(k) if random.random()<.5 else (k,path(k));tr.append(g)
        r=[random.randrange(2) for _ in range(k)];
        if len(set(r))<2: r=[0]+[1]*(k-1)
        rd.append(r)
    tr+=[rg(random.choice((2,3,4,5))) for _ in range(h)]
    n=3+h;bad={}
    pr_=random.choice((.1,.2,.3))
    for i,j in combinations(range(n),2):
        for a in range(tr[i][0]):
            for b in range(tr[j][0]):
                if random.random()<pr_: bad.setdefault((i,j),set()).add((a,b))
    mm=M(tr,bad,rd);SS={mm.show(p) for p in mm.poses}
    # forbid all-off by adding contacts greedily: remove poses showing 000 by extra studs
    for p in [p for p in mm.poses if mm.show(p)==(0,0,0)]:
        if all((p[i],p[j]) not in bad.get((i,j),()) for i,j in combinations(range(n),2)):
            i,j=random.choice([c for c in combinations(range(n),2) ]);bad.setdefault((i,j),set()).add((p[i],p[j]))
    mm=M(tr,bad,rd)
    if exact(mm,L): res[mb1(mm)[2][0]]+=1
print('random exact locks by first Betti number',sorted(res.items()),'of',tries)
