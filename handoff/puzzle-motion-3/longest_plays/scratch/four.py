import sys
sys.path.insert(0,'/home/user/swarm/longest_plays/lab')
from collections import deque
def family(n):
    """forbidden pairs, start and goal of the four-place machine; bars are added at the end"""
    A,B={(0,2)},{(0,0)}; s,t=(0,),(3,); bad=set()
    for z in range(1,n):
        for (i,a) in B: bad.add((i,z,a,0))
        for (i,a) in A: bad.add((i,z,a,1))
        for i in range(z):
            for a in range(4):
                if a!=t[i]: bad.add((i,z,a,2))
        A=A|{(z,0)}; B=B|{(z,2)}
        s,t=s+(1,),s+(3,)
    return bad,s,t
def flood(bad,s,k=4):
    n=len(s); legal=lambda p: all((i,j,p[i],p[j]) not in bad for j in range(n) for i in range(j))
    d={s:0}; q=deque([s]); deg=0
    while q:
        p=q.popleft(); c=0
        for i in range(n):
            for a in (p[i]-1,p[i]+1):
                r=p[:i]+(a,)+p[i+1:]
                if 0<=a<k and legal(r):
                    c+=1
                    if r not in d: d[r]=d[p]+1; q.append(r)
        deg=max(deg,c)
    return d,deg
for n in range(1,7):
    bad,s,t=family(n); d,deg=flood(bad,s)
    print(n,s,t,len(d),d.get(t),(n+4)*2**(n-1)-2,'max degree',deg)
