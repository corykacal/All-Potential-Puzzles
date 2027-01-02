from itertools import product
def G(edges,level,start,goals):
    up={v:set() for v in level};dn={v:set() for v in level}
    for a,b in edges:
        if level[a]>level[b]:a,b=b,a
        assert level[b]==level[a]+1;up[a].add(b);dn[b].add(a)
    return dict(up=up,dn=dn,lev=level,start=start,goals=set(goals))
def step(M,R,c):
    if c=='U':return frozenset(w for v in R for w in M['up'][v])
    if c=='D':return frozenset(w for v in R for w in M['dn'][v])
    if c=='u':return frozenset(v for v in R if M['up'][v])
    if c=='d':return frozenset(v for v in R if M['dn'][v])
def incl(S,T,cmds,H,fh=False):
    """every word over cmds accepted by all of S accepted by T; returns shortest counterexample or None"""
    s=(tuple(frozenset([m['start']]) for m in S),frozenset([T['start']]),0)
    seen={s:''};q=[s]
    for x in q:
        A,R,l=x;w=seen[x]
        if all(a&m['goals'] for a,m in zip(A,S)) and not R&T['goals']:return w
        if fh and (l==H or (l==0 and w)):continue
        for c in cmds:
            B=tuple(step(m,a,c) for m,a in zip(S,A))
            if not all(B):continue
            y=(B,step(T,R,c),l+{'U':1,'D':-1}.get(c,0))
            if y not in seen:seen[y]=w+c;q.append(y)
    return None
if __name__=='__main__':
    S=G([('s','a'),('a','v'),('v','c'),('v','b'),('b','d'),('d','e'),('e','t')],dict(s=0,a=1,v=2,c=3,b=1,d=2,e=3,t=4),'s','t')
    T=G([('s','a'),('a','v1'),('v1','c'),('c','v2'),('v2','b'),('a','v3'),('v3','b'),('b','d'),('d','e'),('e','t')],dict(s=0,a=1,v1=2,c=3,v2=2,v3=2,b=1,d=2,e=3,t=4),'s','t')
    for fh in (False,True):print('loop',fh,incl([S],T,'UD',4,fh),incl([S],T,'UDud',4,fh))
    T2=G([('s','a'),('a','v1'),('v1','c'),('c','v2'),('v2','b'),('b','d'),('d','e'),('e','t'),('a','v3'),('v3','b2'),('b2','d2'),('d2','e2'),('e2','t2')],dict(s=0,a=1,v1=2,c=3,v2=2,b=1,d=2,e=3,t=4,v3=2,b2=1,d2=2,e2=3,t2=4),'s',['t','t2'])
    for fh in (False,True):print('two goals',fh,incl([S],T2,'UD',4,fh),incl([S],T2,'UDud',4,fh))
