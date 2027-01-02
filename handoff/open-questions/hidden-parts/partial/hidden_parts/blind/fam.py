import sys
from collections import deque
def comp(n,p):
    f=list(range(n));g=list(range(n))
    for a,b in p.items(): f[a]=b;g[b]=a
    return f,g
def pair(n,ms,a,b):
    seen={(a,b):0};q=deque([(a,b)])
    while q:
        x=q.popleft()
        if x[0]==x[1]: return seen[x]
        for m in ms:
            y=(m[x[0]],m[x[1]]);y=(min(y),max(y))
            if y not in seen: seen[y]=seen[x]+1;q.append(y)
def reset(n,ms):
    F=(1<<n)-1;seen={F};l=[F];d=0;first=None;got=set()
    while l:
        for s in l:
            if s&(s-1)==0:
                if first is None:first=d
                got.add(s)
        if len(got)==n:return first,d
        nx=[];d+=1
        for s in l:
            for m in ms:
                r=0;t=s
                while t:
                    b=t&-t;r|=1<<m[b.bit_length()-1];t^=b
                if r not in seen:seen.add(r);nx.append(r)
        l=nx
    return first,None
def far(n,h=None):
    h=h or n//2
    r={i:(i+1)%n for i in range(n)};s={0:1,1:0};c={0:h}
    return [x for p in(r,s,c) for x in comp(n,p)]
if __name__=="__main__":
    for n in range(4,16):
        ms=far(n)
        print(n,"worst pair",max(pair(n,ms,a,b) for a in range(n) for b in range(a)),"n^2/8",n*n/8,"reset",reset(n,ms),flush=True)
