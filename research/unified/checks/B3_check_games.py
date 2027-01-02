"""Exact worst-case values by belief iteration. P* (handle graph with stops) against directly coded command puzzles."""
import random, itertools, sys
from fractions import Fraction as F
INF=float('inf')
def solve(start,moves):
    """moves(b)-> None if b is winning else list of (list of (cost,successor)); least fixed point from above"""
    seen={start};st=[start];M={}
    while st:
        b=st.pop();m=moves(b);M[b]=m
        for mv in(m or []):
            for c,s in mv:
                if s not in seen: seen.add(s);st.append(s)
    V={b:(0 if M[b] is None else INF) for b in seen}
    ch=True
    while ch:
        ch=False
        for b in seen:
            if M[b]:
                v=min(max(c+V[s] for c,s in mv) for mv in M[b])
                if v<V[b]: V[b]=v;ch=True
    return V[start]
def split(B,key):
    d={}
    for q in B:d.setdefault(key(q),set()).add(q)
    return [frozenset(x) for x in d.values()]
def start_val(I,r,f): return max(f(B) for B in split(I,lambda q:r[q]))
def menu(n,cmds,q): return tuple((q in f,q in set(f.values())) for f,w in cmds)
def letters(cmds):
    for f,w in cmds:
        yield f,w; yield {v:k for k,v in f.items()},w
def attempt(n,cmds,r,I,G,beta):
    """blocked attempt: back at the seat, pays beta(letter index), learns it was blocked. success pays w."""
    L=list(letters(cmds))
    def mv(B):
        if B<=G: return None
        out=[]
        for i,(f,w) in enumerate(L):
            o=[(w,s) for s in split({f[q] for q in B if q in f},lambda q:r[q])]
            u=frozenset(q for q in B if q not in f)
            if u:o.append((beta[i],u))
            out.append(o)
        return out
    return start_val(I,r,lambda B:solve(B,mv))
def menuval(n,cmds,r,I,G):
    key=lambda q:(r[q],menu(n,cmds,q))
    L=list(letters(cmds))
    def mv(B):
        if B<=G: return None
        return [[(w,s) for s in split({f[q] for q in B},key)] for f,w in L if all(q in f for q in B)]
    return max(solve(B,mv) for B in split(I,key))
def pstar(n,cmds,r,I,G,stops):
    """stops[a]=(tm,tp) dicts"""
    info=[]
    for (f,w),(tm,tp) in zip(cmds,stops):
        im=set(f.values())
        E=[('d',q) for q in f]+[('-',q) for q in range(n) if q not in f]+[('+',q) for q in range(n) if q not in im]
        ta=sorted({0,w}|set(tm.values())|{w-t for t in tp.values()})
        src={e[1]:e for e in E if e[0]!='+'}
        tgt={(f[e[1]] if e[0]=='d' else e[1]):e for e in E if e[0]!='-'}
        info.append((f,w,tm,tp,ta,src,tgt))
    def sig(Q): return [('s',B) for B in split(Q,lambda q:r[q])]
    def mv(st):
        v,B=st
        if v=='s':
            if B<=G: return None
            o=[]
            for a,(f,w,tm,tp,ta,src,tgt) in enumerate(info):
                o.append([(0,((a,0,0),frozenset(src[q] for q in B)))])
                o.append([(0,((a,len(ta)-1,1),frozenset(tgt[q] for q in B)))])
            return o
        a,j,h=v; f,w,tm,tp,ta,src,tgt=info[a]
        # cross the stop line of gap j
        if h==0: bl=frozenset(e for e in B if e[0]=='-' and tm[e[1]]==ta[j])
        else: bl=frozenset(e for e in B if e[0]=='+' and w-tp[e[1]]==ta[j])
        cr=[]
        if bl: cr.append((0,(v,bl)))
        if B-bl: cr.append((0,((a,j,1-h),B-bl)))
        o=[cr]
        if h==0:
            if j==0: o.append([(0,s) for s in sig({e[1] for e in B})])
            else: o.append([(ta[j]-ta[j-1],((a,j-1,1),B))])
        else:
            if j==len(ta)-1: o.append([(0,s) for s in sig({f[e[1]] if e[0]=='d' else e[1] for e in B})])
            else: o.append([(ta[j+1]-ta[j],((a,j+1,0),B))])
        return o
    return max(solve(s,mv) for s in sig(I))
def uni(n,cmds,c):
    return [({q:c*w for q in range(n) if q not in f},{q:c*w for q in range(n) if q not in f.values()}) for f,w in cmds]
if __name__=='__main__':
    # strict gap example: a:0->2, b:0->3, c:1->4, start {0,1}, goal {3,4}
    ex=[({0:2},1),({0:3},1),({1:4},1)]; r=[0]*5;I={0,1};G={3,4}
    st=[({q:F(1,4) for q in range(5) if q not in ex[0][0]},{q:F(1) for q in range(5) if q!=2})]+uni(5,ex,F(1))[1:]
    print('example: physical',pstar(5,ex,r,I,G,st),' bounce-only contract',attempt(5,ex,r,I,G,[F(1,2)]+[2]*5))
    rng=random.Random(7);N=int(sys.argv[1]) if len(sys.argv)>1 else 400;fin=0;half=0
    for _ in range(N):
        n=rng.randint(2,5);cm=[]
        for _ in range(rng.randint(1,3)):
            k=rng.randint(1,n);cm.append((dict(zip(rng.sample(range(n),k),rng.sample(range(n),k))),rng.randint(1,3)))
        r=[rng.randint(0,1) for _ in range(n)]
        I=set(rng.sample(range(n),rng.randint(2,n)));G=frozenset(rng.sample(range(n),rng.randint(1,max(1,n-1))))
        p0=pstar(n,cm,r,I,G,uni(n,cm,0));m=menuval(n,cm,r,I,G); assert p0==m,(cm,r,I,G,p0,m)
        p1=pstar(n,cm,r,I,G,uni(n,cm,1));b=attempt(n,cm,r,I,G,[2*w for f,w in cm for _ in(0,1)]); assert p1==b,(cm,r,I,G,p1,b)
        h=pstar(n,cm,r,I,G,uni(n,cm,F(1,2)));b2=attempt(n,cm,r,I,G,[w for f,w in cm for _ in(0,1)]); assert h<=b2; half+=h<b2
        fin+=m<INF and m>0
    print(N,'random puzzles: t=0 equals menu puzzle, t=w equals bounce cost 2w;',fin,'with finite positive value;',half,'strict at t=w/2')
