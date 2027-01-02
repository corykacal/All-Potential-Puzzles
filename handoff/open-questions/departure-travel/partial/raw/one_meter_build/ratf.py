import sympy as sp, sys
t=sp.symbols('t')
def chis(edges,g,h,p,a,b,BM):
    # edges: list (u,v)
    D=[]
    for i,(u,v) in enumerate(edges): D+= [(u,v,i),(v,u,i)]
    G=lambda r:1/(1-r*t)
    F={}
    tot={0:G(g[a]) if a==b else sp.Integer(0)}
    for B in range(1,BM+1):
        s=0
        for d,(u,v,i) in enumerate(D):
            if p[i]>B: F[d,B]=0; continue
            acc=G(g[u]) if (p[i]==B and u==a) else 0
            for f,(u2,v2,i2) in enumerate(D):
                if v2==u and B-p[i]>=1:
                    w=G(g[u]) - (G(h[i]) if i2==i else 0)
                    acc+=F[f,B-p[i]]*w
            F[d,B]=sp.together(acc*(1-h[i]*t))
            if v==b: s+=F[d,B]*G(g[v])
        tot[B]=sp.together(s)
    cum=0;out={}
    for B in range(BM+1):
        if tot[B]!=0:
            cum=sp.factor(cum+tot[B]); out[B]=cum
    return out
if __name__=="__main__":
    tests=[([(0,1)],[1,1],[2],[1],0,0,8),([(0,1)],[1,1],[2],[1],0,1,7),
     ([(0,1),(1,2)],[0,2,0],[1,1],[1,1],0,2,8),([(0,1),(1,2)],[0,2,0],[1,1],[1,1],1,1,8),([(0,1),(1,2)],[0,2,0],[1,1],[1,3],1,1,10),([(0,1),(1,2)],[0,2,0],[1,1],[1,1],0,0,8),
     ([(0,1),(1,2)],[1,0,1],[1,1],[1,1],0,2,8),([(0,1),(1,2)],[1,1,1],[2,1],[1,2],0,2,9),([(0,1),(1,2)],[1,1,0],[1,1],[1,2],0,2,9),([(0,1),(1,2)],[1,1,1],[1,2],[1,2],0,0,10)]
    for T in tests:
        print(T)
        for B,c in chis(*T).items(): print("   B=%d chi-1= %s"%(B,sp.factor(c-1)))
