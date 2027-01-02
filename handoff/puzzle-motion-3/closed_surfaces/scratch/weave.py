# X = square complex given by commuting involutions s_i on points; parts = sets of walls; each wall crossing interleaved; closure by pair rules.
import itertools, random, sys
from itertools import combinations, product
def walls(s, joined):
    """s: list of involutions (lists) without fixed points. returns wall id of (v,i), side of (v,i), or None if one-sided."""
    n=len(s); N=len(s[0]); wid={}; side={}; k=0; info=[]
    for i in range(n):
        for v0 in range(N):
            if (v0,i) in wid: continue
            wid[v0,i]=k; side[v0,i]=0; st=[v0]
            while st:
                v=st.pop()
                for x,sd in [(s[i][v],1-side[v,i])]+[(s[j][v],side[v,i]) for j in range(n) if frozenset((i,j)) in joined]:
                    if (x,i) in wid:
                        if side[x,i]!=sd: return None
                    else: wid[x,i]=k; side[x,i]=sd; st.append(x)
            info.append(i); k+=1
    return wid,side,info
def crossing(s,joined,wid):
    return {frozenset((wid[v,i],wid[v,j])) for v in range(len(s[0])) for i,j in combinations(range(len(s)),2) if frozenset((i,j)) in joined}
def regions(s,wid,part):
    N=len(s[0]); r=[-1]*N; c=0
    for v0 in range(N):
        if r[v0]>=0: continue
        r[v0]=c; st=[v0]
        while st:
            v=st.pop()
            for i in range(len(s)):
                if wid[v,i] in part: continue
                x=s[i][v]
                if r[x]<0: r[x]=c; st.append(x)
        c+=1
    return r,c
def model(s,joined,wid,side,parts):
    """vertex poses of the subdivided surface"""
    N=len(s[0]); n=len(s); reg=[regions(s,wid,p)[0] for p in parts]; K=range(len(parts))
    use={}
    for w in set(wid.values()): use[w]=[c for c in K if w in parts[c]]
    base=lambda v: [('r',reg[c][v]) for c in K]
    def path(v,i):
        # v on side 0 ; list of dict changes for parts in use
        w=wid[v,i]; u=s[i][v]; cs=use[w]; st={c:('r',reg[c][v]) for c in cs}; out=[dict(st)]
        for lab in ('a','b'):
            for c in cs: st[c]=(lab,w); out.append(dict(st))
        for c in cs: st[c]=('r',reg[c][u]); out.append(dict(st))
        return out
    V=set()
    for v in range(N):
        V.add(tuple(base(v)))
        for i in range(n):
            if side[v,i]: continue
            for d in path(v,i):
                b=base(v)
                for c,x in d.items(): b[c]=x
                V.add(tuple(b))
            for j in range(i+1,n):
                if frozenset((i,j)) in joined and not side[v,j]:
                    for d in path(v,i):
                        for e in path(v,j):
                            b=base(v)
                            for c,x in d.items(): b[c]=x
                            for c,x in e.items(): b[c]=x
                            V.add(tuple(b))
    # expected number if injective
    exp=N+sum(1 for v in range(N) for i in range(n) if not side[v,i])*0
    for v in range(N):
        for i in range(n):
            if not side[v,i]: exp+=3*len(use[wid[v,i]])-1
            for j in range(i+1,n):
                if frozenset((i,j)) in joined and not side[v,i] and not side[v,j]:
                    exp+=(3*len(use[wid[v,i]])-1)*(3*len(use[wid[v,j]])-1)
    return V,exp,use
def closure(V,limit=10**6):
    V=list(V); K=len(V[0]); rel={(a,b):{(x[a],x[b]) for x in V} for a,b in combinations(range(K),2)}
    P=[()]
    for p in range(K):
        pos=sorted({x[p] for x in V})
        by=[]
        P=[x+(y,) for x in P for y in pos if all((x[q],y) in rel[q,p] for q in range(p))]
        if len(P)>limit: return None
    return P
C5={frozenset((i,(i+1)%5)) for i in range(5)}
def quotient(A,n=5):
    span={0}
    for a in A: span|={x^a for x in span}
    rep=lambda x: min(x^a for a in span)
    V=sorted({rep(x) for x in range(1<<n)}); ix={v:k for k,v in enumerate(V)}
    return [[ix[rep(v^(1<<i))] for v in V] for i in range(n)]
if __name__=='__main__':
    b=lambda t:sum(1<<i for i,c in enumerate(t) if c=='1')
    s=quotient([b('11111'),b('10100')]); wid,side,info=walls(s,C5); print('walls letters',info)
    L=lambda *ls:{w for w,i in enumerate(info) if i in ls}
    for parts in ([L(0,2),L(1,3),L(1,4)],):
        V,exp,use=model(s,C5,wid,side,parts); P=closure(V); print(len(V),exp,len(P))
