# universal machine, n>=4.  belief t (a setting) x mode.
# modes: [p_k g X_k g] for k=0..n-1, then [p_k g] for k=0..n-1 (second copy)
import sys
def machine(n,A,full=False,copies=2):
    S=set(A); V=sorted(S)
    M=[]
    for k in range(n): M+=[('p',k),None,('X',k),None]
    for k in range(n): M+=[('p',k),None]
    M.pop()
    if copies==1: M=M[:4*n]
    first={k:4*k+2 for k in range(n)}            # window: strictly after X_k ...
    last={k:4*n+2*k if copies==2 else 10**9 for k in range(n)}   # ... strictly before the second p_k
    import itertools
    B=sorted(itertools.product((0,1),repeat=n)) if full else V
    bars=[];cuts=[]
    for j in range(n):
        pos=[]
        for v in (0,1):
            k=len(pos)
            for s in B:
                if s[j]==v: pos+=[(s,m) for m in range(len(M))]
            if k==len(pos): pos.append(None)
            if v==0:c=len(pos)
        bars.append(pos);cuts.append(c)
    def flip(s,i): return s[:i]+(1-s[i],)+s[i+1:]
    def near(p,q):
        if p[0] not in S or q[0] not in S or abs(p[1]-q[1])>1: return False
        d=[i for i in range(n) if p[0][i]!=q[0][i]]
        if not d: return True
        return len(d)==1 and all(first[d[0]]<m<last[d[0]] for m in (p[1],q[1]))
    def points(p,y,r):
        """position p lets bar y, which reads r, pass"""
        k=M[p[1]]
        if p[0] not in S or k is None or k[1]!=y: return False
        return p[0][y]==r if k[0]=='p' else flip(p[0],y) in S
    def legal(x,a,y,b):
        p=bars[x][a];q=bars[y][b]
        if p is None or q is None: return False
        return near(p,q) or points(p,y,int(b>=cuts[y])) or points(q,x,int(a>=cuts[x]))
    return [len(b) for b in bars],cuts,legal,bars
def dump(n,A,f,**k):
    sz,c,L,_=machine(n,A,**k)
    print(n,file=f);print(*sz,file=f);print(*c,file=f)
    print(len(A),*[sum(b<<i for i,b in enumerate(s)) for s in A],file=f)
    for x in range(n):
        for y in range(x+1,n):
            for a in range(sz[x]): print(''.join('1' if L(x,a,y,b) else '0' for b in range(sz[y])),file=f)
if __name__=='__main__':
    kw={}
    if sys.argv[1]=='full': kw['full']=True;sys.argv.pop(1)
    if sys.argv[1]=='one': kw['copies']=1;sys.argv.pop(1)
    n=int(sys.argv[1]);A=[tuple(map(int,w)) for w in sys.argv[2:]]
    dump(n,A,sys.stdout,**kw)
def show(q,n=int(sys.argv[1]) if sys.argv[1:2] and sys.argv[1].isdigit() else 4):
    M=[]
    for k in range(n): M+=['p%d'%k,'g%d'%k,'X%d'%k,'h%d'%k]
    for k in range(n): M+=['P%d'%k,'G%d'%k]
    return 'dead' if q is None else ''.join(map(str,q[0]))+':'+M[q[1]]
