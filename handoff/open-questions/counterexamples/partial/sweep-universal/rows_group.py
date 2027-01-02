"""Rebuild the nine and eleven reading group presentation rows from the prose alone and test every pair and chain."""
import random, itertools
def build(g, rels, split=False):
    V={}; verts=['U','V']; edges={}; faces={}
    edges['c']=('U','V')
    for i in range(g+1): edges['e%d'%i]=('U','V')
    faces['H']=(['U','V'],['c','e0'])
    special=set(); disks=[]
    for r,rel in enumerate(rels):
        steps=['c','c']
        for x in rel: steps += ['e%d'%x,'e0'] if x>0 else ['e0','e%d'%-x]
        n=len(steps); pv=[('p',r,i) for i in range(n)]; verts+=pv
        special.add(pv[-1])
        for i in range(n):
            edges[('s',r,i)]=(('U','V')[i%2],pv[i])
            edges[('q',r,i)]=(pv[i],pv[(i+1)%n])
        for i in range(n):
            faces[('Q',r,i)]=(['U','V',pv[i],pv[(i+1)%n]],[steps[i],('s',r,i),('s',r,(i+1)%n),('q',r,i)])
        faces[('D',r)]=(list(pv),[('q',r,i) for i in range(n)])
        disks.append((n,steps))
    rows=[]
    def corners(x): return edges[x] if x in edges else faces[x][0]
    upper=list(edges)+list(faces)
    w1={};w2={}
    for v in verts:
        w1[v]=4 if v=='U' else 3 if v=='V' else 0
        w2[v]=0 if v=='U' else 2 if v=='V' else 4 if v in special else 0
    for x in upper:
        if x=='H' or isinstance(x,str): a,b=0,1
        elif x[0]=='s': a,b=(0,3) if edges[x][0]=='U' else (1,1)
        elif x[0] in('q','D'): a,b=2,1
        else: a,b=0,1
        if any(c in special for c in corners(x)): b=0
        w1[x]=a;w2[x]=b
    rows+= [(w1,4),(w2,4)]
    for rev in (0,1):
        sc={'U':0,'V':0}; pos=0
        for r in (range(len(rels))[::-1] if rev else range(len(rels))):
            n=disks[r][0]; path=list(range(n-1))
            if rev: path=path[::-1]
            sc[('p',r,n-1)]=pos
            for i in path: sc[('p',r,i)]=pos; pos+=1
        m=max(sc.values())
        top={x:max(sc[c] for c in corners(x)) for x in upper}
        if not split:
            R=lambda j:2**(m-j+1)-2
            d=2*R(0)+1
            w={v:d-R(sc[v]) for v in verts}
            for x in upper: w[x]=R(top[x])//2
            rows.append((w,d))
        else:
            R=lambda j:m-j
            d=2*R(0)+1
            for grp in (edges,faces):
                w={v:d-R(sc[v]) for v in verts}
                for x in upper: w[x]=R(top[x]) if x in grp else 0
                rows.append((w,d))
    # faces
    base=['c']+['e%d'%i for i in range(g+1)]
    first=[]
    for b in base:
        first+=[('Q',r,i) for r,(n,st) in enumerate(disks) for i in range(n) if st[i]==b]
        if b=='c': first.append('H')
    D=[('D',r) for r in range(len(rels))]
    o3=[];o4=[]
    for r in range(len(rels)):
        n=disks[r][0]; o3+=[('D',r)]+[('Q',r,i) for i in list(range(1,n))+[0]]
    for r in range(len(rels))[::-1]:
        n=disks[r][0]; o4+=[('D',r)]+[('Q',r,i) for i in (list(range(1,n))+[0])[::-1]]
    orders=[first+D, first[::-1]+D, o3+['H'], o4+['H']]
    M=len(faces); d=2*M+1
    for k,o in enumerate(orders):
        assert len(o)==M
        A=M+1 if k==0 else 0
        t={f:i+1 for i,f in enumerate(o)}
        w={v:0 for v in verts}
        for f in faces: w[f]=A+t[f]
        for e in edges: w[e]=d-A-max([t[f] for f in faces if e in faces[f][1]],default=0)
        rows.append((w,d))
    below={}
    for v in verts: below[v]=set()
    for e in edges: below[e]=set(edges[e])
    for f in faces: below[f]=set(faces[f][0])|set(faces[f][1])
    return verts,edges,faces,rows,below
def check(g,rels,split):
    verts,edges,faces,rows,below=build(g,rels,split)
    st=verts+list(edges)+list(faces)
    s=sum(map(len,rels)); l=len(rels)
    assert len(st)==g+5+8*s+9*l,(len(st))
    for w,d in rows: assert all(0<=w[x]<=d for x in st)
    bad=[]
    for a,b in itertools.combinations(st,2):
        inc=a in below[b] or b in below[a]
        ok=all(w[a]+w[b]<=d for w,d in rows)
        if inc!=ok: bad.append((a,b,inc))
    for f in faces:
        for e in faces[f][1]:
            for v in edges[e]:
                if not all(w[a]+w[e]+w[f]<=d for a in [v] for w,d in rows): bad.append((v,e,f))
    return bad,max(d for w,d in rows),len(st)
if __name__=='__main__':
    print(check(2,[[1,2,-1,-2]],False),check(2,[[1,2,-1,-2]],True))
    for g,rels in [(0,[]),(1,[]),(3,[]),(1,[[1]]),(1,[[-1]]),(1,[[1,-1]]),(1,[[1],[1]]),(2,[[2],[1]]),(1,[[1,1]])]:
        print(g,rels,check(g,rels,False),check(g,rels,True))
    random.seed(1); n=0
    for _ in range(400):
        g=random.randint(1,3); rels=[[random.choice([-1,1])*random.randint(1,g) for _ in range(random.randint(1,4))] for _ in range(random.randint(0,3))]
        for sp in (0,1):
            b=check(g,rels,sp)[0]; n+=1
            if b: print('BAD',g,rels,sp,b[:3]); raise SystemExit
    print('ok',n)
