import sys, networkx as nx
n=int(sys.argv[1]); N=1<<n
def faces_of(A):
    # all faces (v,mask) v&mask==0 inside A
    F=set((v,0) for v in range(N) if A>>v&1); lay=set(F)
    while lay:
        nx_=set()
        for (v,m) in lay:
            for k in range(n):
                b=1<<k
                if not (v|m)&b and (v,m) in F and (v|b,m) in F: nx_.add((v,m|b))
        F|=nx_; lay=nx_
    return F
def goc(A):
    F=faces_of(A)
    up=lambda v,m,k:(v&~(1<<k),m|1<<k)
    mx=[f for f in F if not any(not f[1]>>k&1 and up(*f,k) in F for k in range(n))]
    sub=lambda q,c: q[1]&~c[1]==0 and (q[0]^c[0])&~c[1]==0
    edges=[]; 
    inter={}
    for i in range(len(mx)):
        for j in range(i):
            a,b=mx[i],mx[j]
            if (a[0]^b[0])&~a[1]&~b[1]: continue
            m=a[1]&b[1]; v=((a[0]&~a[1])|(b[0]&~b[1]))&~m
            inter.setdefault((v,m),[]).append((i,j))
    E=[]
    for q in sorted(F,key=lambda f:-bin(f[1]).count('1')):
        S=[i for i,c in enumerate(mx) if sub(q,c)]
        G=nx.Graph(); G.add_nodes_from(S)
        G.add_edges_from((i,j) for i,j in E if i in G and j in G)
        if G.number_of_edges()>len(S)-nx.number_connected_components(G): return None,q
        comp=list(nx.connected_components(G))
        r=[next(iter(c)) for c in comp]
        E+= [(r[0],x) for x in r[1:]]
    return (mx,E),None
def chordal(A):
    for v in range(N):
        if A>>v&1:
            G=nx.Graph(); D=[k for k in range(n) if A>>(v^1<<k)&1]; G.add_nodes_from(D)
            G.add_edges_from((a,b) for a in D for b in D if a<b and A>>(v^1<<a^1<<b)&1)
            if not nx.is_chordal(G): return v
    return None
if __name__=='__main__':
    full=(1<<N)-1; bad=0;tot=0
    for l in open(f'mind{n}.txt'):
        D=int(l); A=full&~D; r,q=goc(A); c=chordal(A); tot+=1
        assert (r is None)==(c is not None)
        if r is None:
            bad+=1
            if bad<15: print('BAD',[format(v,f'0{n}b') for v in range(N) if D>>v&1],format(c,f'0{n}b'))
    print(tot,'bad',bad)
