# p=2 equal rings: shortest legal words between "one ring pure" states
import sys
from collections import deque
from comp import places,moves
def run(N1,c1,N2,c2,show=3):
    A,B=places(N1,c1,N2,c2); n=N1+N2-2
    def st(ring,i,j):
        s=['m' if k in A else 'b' for k in range(n)]
        if ring=='A':
            for k in range(n): s[k]='b'
            for k in A:s[k]='m'
            s[A[i%N1]]=s[A[j%N1]]='.'
        else:
            for k in range(n): s[k]='m'
            for k in B:s[k]='b'
            s[B[i%N2]]=s[B[j%N2]]='.'
        return ''.join(s)
    types={}
    for d in range(1,N1//2+1):
        for i in range(N1): types[st('A',i,i+d)]=('A',d)
    for d in range(1,N2//2+1):
        for i in range(N2):
            types.setdefault(st('B',i,i+d),('B',d))
    print('N1',N1,c1,'N2',N2,c2)
    for d in range(1,N1//2+1):
        src=[st('A',i,i+d) for i in range(N1)]
        par={s:None for s in src};q=deque(src);found={('A',d):''}
        while q:
            x=q.popleft()
            t=types.get(x)
            if t and t not in found:
                w=[];y=x
                while par[y]: w.append(par[y][0]); y=par[y][1]
                w=''.join(reversed(w)); found[t]=(y.replace('.','.'),w)
                if len(found)>show: break
                continue
            for k,y in moves(x,A,B):
                if y not in par: par[y]=(k,x);q.append(y)
        def comp(w):
            o='';i=0
            while i<len(w):
                j=i
                while j<len(w) and w[j]==w[i]:j+=1
                o+={'a':'a+','A':'a-','c':'b+','C':'b-'}[w[i]]+str(j-i)+' ';i=j
            return o
        for t,v in found.items():
            if v: print('  A%d -> %s%d'%(d,*t),comp(v[1]),' start',v[0])
a=list(map(int,sys.argv[1:]));run(*a)
