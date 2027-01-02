# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import itertools, sys, time
N=int(sys.argv[1]); cap=float(sys.argv[2]); 
full=(1<<(1<<N))-1
IN=[sum(1<<x for x in range(1<<N) if not x>>i&1) for i in range(N)]
tr=list(itertools.combinations(range(N),3))
cube=[[0]*(1<<N) for _ in tr]
for a,T in enumerate(tr):
    for v in range(1<<N):
        m=full
        for i in T: m&=(full&~IN[i]) if v>>i&1 else IN[i]
        cube[a][v]=m
sh=[1<<i for i in range(N)]
pairs=list(zip(IN,sh))
def dist(A,t):
    seen=1;fr=1;d=0;t=1<<t
    while fr:
        if fr&t: return d
        n=0
        for lo,s in pairs: n|=(fr&lo)<<s|fr>>s&lo
        fr=n&A&~seen; seen|=fr; d+=1
    return -1
count={}; best={}
t0=time.time(); nodes=0
def go(path,flips,U,used):
    global nodes
    v=path[-1]; L=len(path)-1
    count[L]=count.get(L,0)+1
    if L not in best: best[L]=''.join(chr(97+i) for i in flips)
    if time.time()-t0>cap: return
    for i in range(min(used+1,N)):
        w=v^1<<i
        if flips and i==flips[-1]: continue
        nodes+=1
        V=[u|c[w] for u,c in zip(U,cube)]
        A=full
        for u in V: A&=u
        if dist(A,w)==L+1:
            go(path+[w],flips+[i],V,max(used,i+1))
go([0],[],[c[0] for c in cube],0)
print(N,'nodes',nodes,round(time.time()-t0,1),'s', 'finished' if time.time()-t0<cap else 'CUT')
print(count); L=max(best); print(L,best[L])
