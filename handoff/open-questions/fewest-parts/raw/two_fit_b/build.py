# candidate universal machine: n>=4 bars, belief blocks (vertices, edges of the rule graph) x modes
import sys, itertools, random
def blocks(n,A):
    V=sorted(A); S=set(A)
    E=[(s,i) for s in V for i in range(n) if s[i]==0 and s[:i]+(1,)+s[i+1:] in S]
    return V,E
def machine(n,A,modes=None):
    V,E=blocks(n,A)
    M=2*n-1
    bars=[];cuts=[]
    for j in range(n):
        pos=[];c=None
        for v in (0,1):
            k=0
            for s in V:
                if s[j]==v:
                    pos+=[('V',s,None,m) for m in range(M)];k+=1
            for s,i in E:
                if i!=j and s[j]==v:
                    pos+=[('E',s,i,m) for m in range(M)];k+=1
            if k==0: pos.append(None)
            if v==0:c=len(pos)
        bars.append(pos);cuts.append(c)
    def near(p,q):
        if p[:3]==q[:3]: return True
        if p[0]==q[0]: return False
        if p[0]=='E': p,q=q,p
        s=p[1]; t,i=q[1],q[2]
        return all(a==b for k,(a,b) in enumerate(zip(s,t)) if k!=i)
    def tol(p,y,r):
        return r==p[1][y] or (p[0]=='E' and p[2]==y)
    def legal(x,a,y,b):
        p=bars[x][a];q=bars[y][b]
        if p is None or q is None: return False
        if abs(p[3]-q[3])<=1 and near(p,q): return True
        if p[3]==2*y and tol(p,y,int(b>=cuts[y])): return True
        if q[3]==2*x and tol(q,x,int(a>=cuts[x])): return True
        return False
    return [len(b) for b in bars],cuts,legal,bars
def dump(n,A,f):
    sz,c,L,_=machine(n,A)
    print(n,file=f);print(*sz,file=f);print(*c,file=f)
    print(len(A),*[sum(b<<i for i,b in enumerate(s)) for s in A],file=f)
    for x in range(n):
        for y in range(x+1,n):
            for a in range(sz[x]): print(''.join('1' if L(x,a,y,b) else '0' for b in range(sz[y])),file=f)
if __name__=='__main__':
    n=int(sys.argv[1]);A=[tuple(map(int,w)) for w in sys.argv[2:]]
    dump(n,A,sys.stdout)
