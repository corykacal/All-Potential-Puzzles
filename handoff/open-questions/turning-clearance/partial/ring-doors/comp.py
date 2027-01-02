import sys
from itertools import permutations
from collections import Counter
def places(N1,c1,N2,c2):
    A=list(range(N1)); q=N1; B=[]
    for i in range(N2):
        if i==0:B.append(0)
        elif i==c2:B.append(c1)
        else:B.append(q);q+=1
    return A,B
def multis(p,b,m):
    def rec(s,p,b,m):
        if p+b+m==0: yield ''.join(s);return
        for ch,k in (('.',p),('b',b),('m',m)):
            if k:
                s.append(ch); yield from rec(s,p-(ch=='.'),b-(ch=='b'),m-(ch=='m')); s.pop()
    yield from rec([],p,b,m)
def turn(s,R,d):
    t=list(s);N=len(R)
    for k in range(N): t[R[(k+d)%N]]=s[R[k]]
    return ''.join(t)
def moves(s,A,B):
    if s[0]!='b': yield 'a',turn(s,A,1)
    if s[A[1]]!='b': yield 'A',turn(s,A,-1)
    if s[0]!='m': yield 'c',turn(s,B,1)
    if s[B[1]]!='m': yield 'C',turn(s,B,-1)
def comps(N1,c1,N2,c2,p,b,m):
    A,B=places(N1,c1,N2,c2); seen={};out=[]
    for s in multis(p,b,m):
        if s in seen: continue
        seen[s]=len(out);st=[s];c=[]
        while st:
            x=st.pop();c.append(x)
            for _,y in moves(x,A,B):
                if y not in seen: seen[y]=len(out);st.append(y)
        out.append(c)
    return A,B,sorted(out,key=len)
if __name__=='__main__':
    a=list(map(int,sys.argv[1:]))
    N1,c1,N2,c2=a[:4]; p,b,m=a[4:7] if len(a)>4 else (2,N1-2,N2-2)
    A,B,o=comps(N1,c1,N2,c2,p,b,m)
    for c in o[:-1]:
        # degree profile
        pr=Counter((len([1 for k,_ in moves(s,A,B) if k in 'ac']),len([1 for k,_ in moves(s,A,B) if k in 'AC'])) for s in c)
        print(len(c),dict(pr))
        s=c[0];path=[]
        for _ in range(60):
            print('   A:',''.join(s[i] for i in A),' B:',''.join(s[i] for i in B),' ',[k for k,_ in moves(s,A,B)]) if _<14 else None
            f=[(k,y) for k,y in moves(s,A,B) if k in 'ac']
            if not f:break
            path.append(f[0][0]); s=f[0][1]
            if s==c[0]:break
        print('   forward word',''.join(path))
