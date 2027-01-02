# Moonstone. Example pattern, its start and a 20-turn solution. Run: python moonstone_example.py
import collections, random
nb=[[2,4,3,5],[2,5,3,4],[4,0,5,1],[4,1,5,0],[0,2,1,3],[0,3,1,2]]; N='RLFBUD'   # axes +x -x +y -y +z -z
P=[[c=='1' for c in p] for p in ["1000","1000","1010","1110","1000","1100"]]; home=tuple(1731>>(2*i)&3 for i in range(6))
def legal(k):
    for a in range(6):
        for q in range(4):
            b=nb[a][q]
            if b>a and P[a][(q-k[a])%4] and P[b][(nb[b].index(a)-k[b])%4]: return False
    return True
def succ(k): return [(a,s,t) for a in range(6) for s in (1,3) for t in [k[:a]+((k[a]+s)%4,)+k[a+1:]] if legal(t)]
def bfs(s):
    d={s:0};w={s:1};q=collections.deque([s])
    while q:
        u=q.popleft()
        for a,s_,v in succ(u):
            if v not in d: d[v]=d[u]+1;w[v]=0;q.append(v)
            if d[v]==d[u]+1: w[v]+=w[u]
    return d,w
d,w=bfs(home)
one=sorted(((d[u],u) for u in d if sum(x!=y for x,y in zip(u,home))==1),reverse=True)
print('home',home,'positions',len(d),'deepest',max(d.values()))
print('one-cap-wrong starts:',[(n,N[[x!=y for x,y in zip(u,home)].index(True)],(u[[x!=y for x,y in zip(u,home)].index(True)]-home[[x!=y for x,y in zip(u,home)].index(True)])%4*90) for n,u in one])
s=one[0][1]; u=s; path=[];right=[5]
while u!=home:
    a,t,v=next((a,t,v) for a,t,v in succ(u) if d[v]==d[u]-1); path.append(N[a]+('+' if t==1 else '-')); u=v; right.append(sum(x==y for x,y in zip(u,home)))
print('start',s,'shortest solutions',w[s]); print(' '.join(path)); print('caps right along it',right)
def eyes(k): return [N[a]+N[nb[a][q]] for a in range(6) for q in range(4) if nb[a][q]>a and not P[a][(q-k[a])%4] and not P[nb[a][q]][(nb[nb[a][q]].index(a)-k[nb[a][q]])%4]]
print('open eyes at home',eyes(home),'at start',eyes(s)); print('legal turns at start',[(N[a]+('+' if t==1 else '-')) for a,t,_ in succ(s)])
rng=random.Random(3);T=[]
for _ in range(2000):
    u=s;n=0;last=None
    while u!=home:
        o=[v for _,_,v in succ(u)]; o=[v for v in o if v!=last] or o; last,u=u,rng.choice(o); n+=1
    T.append(n)
T.sort(); print('random play without undoing: median',T[1000],'turns, lucky 5%',T[100])
# what the home choice gives: for each home in this component, deepest start and hardest one-cap start
res=[]
for h in d:
    e,_=bfs(h); o=[(e[x]) for x in e if sum(p!=q for p,q in zip(x,h))==1]; res.append((max(e.values()),max(o) if o else 0))
print('over all 120 homes: deepest',collections.Counter(r[0] for r in res),'| one-cap',collections.Counter(r[1] for r in res))
