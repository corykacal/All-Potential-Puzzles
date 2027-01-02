# shortest legal word (single turns, runs cost 1) from a rigid configuration to lower w at X=plain
import sys,heapq
from collections import deque
from comp import places,turn,moves
def go(c,u,d,v,L,M,y='b',w_only=True):
    N1,N2=c+u,d+v
    A,B=places(N1,c,N2,d);n=N1+N2-2
    s=['?']*n
    for i in range(1,N1):
        if i!=c: s[A[i]]='b' if (i-c if i>c else 1-(c-i)) in M else 'm'
    for i in range(1,N2):
        if i!=d: s[B[i]]='m' if (i-d if i>d else 1-(d-i)) in L else 'b'
    s[0]='.';s[c]=y;s=''.join(s)
    f=lambda s:(s[0],s[c],''.join(s[A[i]] for i in range(1,c)),''.join(s[A[i]] for i in range(c+1,N1)),''.join(s[B[i]] for i in range(1,d)),''.join(s[B[i]] for i in range(d+1,N2)))
    def w(s): return sum(s[A[i]]=='b' for i in range(1,N1) if i!=c)+sum(s[B[i]]=='m' for i in range(1,N2) if i!=d)
    w0=w(s);par={s:None};q=deque([s])
    while q:
        x=q.popleft()
        if x[0]=='.' and w(x)<w0:
            t=x;p=[]
            while par[t]:p.append((par[t][0]+str(par[t][2]),t));t=par[t][1]
            print(f(s),'w',w0)
            for k,t in reversed(p):print(k,f(t),'w',w(t))
            return
        for R,sg,bl in((A,1,'b'),(A,-1,'b'),(B,1,'m'),(B,-1,'m')):
            t=x
            for k in range(1,len(R)):
                if (t[0] if sg==1 else t[R[1]])==bl:break
                t=turn(t,R,sg)
                if t not in par:par[t]=(('a' if R is A else 'b')+('+' if sg==1 else '-'),x,k);q.append(t)
if __name__=='__main__':
    go(3,5,4,8,{2,6},{3,4}); go(3,5,4,8,{3,7},{2,3}); go(2,7,4,8,{3,7},{2,5})
