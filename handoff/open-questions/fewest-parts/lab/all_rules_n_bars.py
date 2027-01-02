# universal machine, n>=4.  position = (belief t, lane i, step c), 0<=c<2n.
# even c: points to bar (i+c/2) mod n.  c=0: cross (lets bar i stand on either side if t and t+e_i are allowed).
# even c>0: lets that bar pass while it reads as t says.
import sys,itertools
def machine(n,A,full=False):
    S=set(A); L=2*n
    B=sorted(itertools.product((0,1),repeat=n)) if full else sorted(S)
    bars=[];cuts=[]
    for j in range(n):
        pos=[]
        for v in (0,1):
            k=len(pos)
            for s in B:
                if s[j]==v: pos+=[(s,m) for m in range(n*L)]
            if k==len(pos): pos.append(None)
            if v==0:c=len(pos)
        bars.append(pos);cuts.append(c)
    flip=lambda s,i: s[:i]+(1-s[i],)+s[i+1:]
    def near(p,q):
        if p[0] not in S or q[0] not in S or abs(p[1]-q[1])>1: return False
        d=[i for i in range(n) if p[0][i]!=q[0][i]]
        return not d or len(d)==1 and all(m//L==d[0] and m%L for m in (p[1],q[1]))
    def points(p,y,r):
        i,c=divmod(p[1],L)
        if p[0] not in S or c%2 or (i+c//2)%n!=y: return False
        return p[0][y]==r if c else flip(p[0],y) in S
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
def show(q):
    return 'dead' if q is None else ''.join(map(str,q[0]))+':%d.%d'%divmod(q[1],2*len(q[0]))
if __name__=='__main__':
    kw={}
    if sys.argv[1]=='full': kw['full']=True;sys.argv.pop(1)
    n=int(sys.argv[1]);A=[tuple(map(int,w)) for w in sys.argv[2:]]
    dump(n,A,sys.stdout,**kw)
