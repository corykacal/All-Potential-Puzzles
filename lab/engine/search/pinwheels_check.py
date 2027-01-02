# Pinwheels. Second solver for a four wheel, a five wheel and an older eight wheel board. Run: python pinwheels_check.py
# Independent check of CLOVERLEAF boards: each wheel is a tuple of its four corners as they stand now (NW,NE,SE,SW); riding a side rotates the tuple.
from collections import deque, Counter
def solve(rows,missing,A,B,name):
    R,C=len(rows),len(rows[0]);wheels={};ids=[]
    for r in range(R):
        for c in range(C):
            if rows[r][c]!='post': wheels[(r,c)]=len(ids);ids.append(tuple(ch=='O' for ch in rows[r][c]))
    miss=set()
    for m in missing.split(): miss.add((int(m[0]),int(m[1]),m[2]))
    def nb(s):
        (i,j),W=s
        for di,dj in ((0,1),(0,-1),(1,0),(-1,0)):
            i2,j2=i+di,j+dj
            if not(0<=i2<=R and 0<=j2<=C): continue
            k=(min(i,i2),min(j,j2),'E' if dj else 'S')
            if k in miss: continue
            sides=[(i-1,min(j,j2)),(i,min(j,j2))] if dj else [(min(i,i2),j-1),(min(i,i2),j)]
            W2=list(W);ok=True
            for b in sides:
                if b not in wheels: continue
                w=wheels[b];corner={(0,0):0,(0,1):1,(1,1):2,(1,0):3}
                c0=corner[(i-b[0],j-b[1])];c1=corner[(i2-b[0],j2-b[1])]
                if not W[w][c0]: ok=False;break
                t=W[w];W2[w]=(t[3],t[0],t[1],t[2]) if (c1-c0)%4==1 else (t[1],t[2],t[3],t[0])
            if ok: yield ((i2,j2),tuple(W2))
    def bfs(src):
        d={s:0 for s in src};q=deque(src)
        while q:
            u=q.popleft()
            for v in nb(u):
                if v not in d: d[v]=d[u]+1;q.append(v)
        return d
    comp=bfs([(A,tuple(ids))]);sa=[s for s in comp if s[0]==A];sb=[s for s in comp if s[0]==B];da=bfs(sa);db=bfs(sb)
    ab=[db[s] for s in sa];ba=[da[s] for s in sb]
    print(f"{name}: states {len(comp)}; A->B {min(ab)}..{max(ab)}; B->A {min(ba)}..{max(ba)}; wheel settings at A {len(sa)}, at B {len(sb)}; choices per state {dict(sorted(Counter(len(set(nb(s))) for s in comp).items()))}")
solve([['post','OOOx','post'],['OxxO','post','OxOO'],['post','OxxO','post']],'01S 10E 20E 21S 22E 22S 30E',(3,0),(3,1),'4 wheels')
solve([['xxOO','post','OxOO'],['post','OOOx','post'],['OxOO','post','xOOx']],'00S 01S 12E 12S 21S 22E 32E',(3,3),(0,0),'5 wheels')
solve([['xOOx','post','OOxx','post'],['post','xOOx','post','xOxO'],['OOOO','post','OOOO','post'],['post','xOOO','post','OOOO']],'00E 02S 04S 10E 11S 13E 21S 23E 31S 33E',(1,4),(0,0),'8 wheels')
