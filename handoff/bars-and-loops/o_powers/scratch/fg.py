# free group words as tuples of nonzero ints; compute Gamma'_{3,8} relators in F6
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==-x: o.pop()
        else: o.append(x)
    return tuple(o)
def mul(*ws):
    o=[]
    for w in ws:
        for x in w:
            if o and o[-1]==-x: o.pop()
            else: o.append(x)
    return tuple(o)
def inv(w): return tuple(-x for x in reversed(w))
def cyc(w):
    w=list(red(w))
    while len(w)>1 and w[0]==-w[-1]: w=w[1:-1]
    return tuple(w)
# positions j = 0.. ; c_j known as words in generators 1..6 = c_0..c_5
LEN=24
def Rmid(a1,a2,a3,a4,a5):
    return mul(a1,a2,a1,a2,a3,a2,a3,a4,a3,a2,a1,a2,a3,a2,a3,a4,a3,a4,a5,a4,a3,a2,a3,a4,a3,a4,a5,a4,a5)
def forward(c,n):
    c=list(c)
    while len(c)<n:
        j=len(c)
        c.append(inv(mul(Rmid(c[j-1],c[j-2],c[j-3],c[j-4],c[j-5]),c[j-6])))
    return c
def rows(c,R):
    f=[[() for _ in c],list(c)]
    for i in range(2,R):
        h=min(len(f[i-1]),len(f[i-2]))-1
        f.append([mul(inv(f[i-1][j+1]),f[i-2][j+1],f[i-2][j]) for j in range(h)])
    return f
def rel(f,i,j):
    L=mul(*[f[i][j-k] for k in range(7)])
    r=mul(f[i+1][j],f[i+1][j-1],f[i+1][j-2],f[i+3][j-3],f[i+3][j-4],f[i+5][j-5],f[i+5][j-6])
    return mul(L,inv(r))
if __name__=="__main__":
    c=forward([(i,) for i in range(1,7)],10)
    for j in range(6,10): print(j,len(c[j]),c[j] if len(c[j])<60 else '')
    f=rows(c,8)
    print('row0 check',[len(rel(f,0,j)) for j in range(6,9)])
    for j in (6,7,8):
        u=rel(f,1,j); u=cyc(u)
        print('row1',j,len(u),u if len(u)<400 else '')
        ab=[sum((x==k)-(x==-k) for x in u) for k in range(1,7)]
        print('   abelianized',ab)
