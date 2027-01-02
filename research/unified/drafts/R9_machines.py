"""Referee R9. Machine reductions of B2/NOTE.md rebuilt from the text of the note only (no import of the author's files).
A puzzle is explicit: reading of every state, commands as dicts state -> set of results, reference as dict reading -> list of sets."""
import random, sys, collections
def beliefs_win(read, cmds, ref, start):
    """gfp over reachable beliefs; returns (win, largest number of legal commands met at one belief and request)."""
    opt={}; todo=[start]; wide=0
    while todo:
        B=todo.pop()
        if B in opt: continue
        o=read[next(iter(B))]; rows=[]
        for S in ref[o]:
            row=[]
            for c in cmds:
                if not all(c.get(q) for q in B): continue
                im=set().union(*(c[q] for q in B))
                if not all(read[p] in S for p in im): continue
                parts=collections.defaultdict(set)
                for p in im: parts[read[p]].add(p)
                row.append([frozenset(v) for v in parts.values()])
            wide=max(wide,len(row)); rows.append(row); todo+=[b for r in row for b in r]
        opt[B]=rows
    W=set(opt)
    while True:
        bad=[B for B in W if any(not any(all(b in W for b in r) for r in row) for row in opt[B])]
        if not bad: return start in W, wide
        W.difference_update(bad)
def separate_runs(read, cmds, ref, starts):
    """One request per reading, deterministic reference: a prescription is one endless command word.  Every hidden start is
    simulated on its own; look for an endless common legal word by looking for a cycle of the tuple of poses."""
    color={}; sys.setrecursionlimit(100000)
    def dfs(v):
        color[v]=1; S=ref[read[v[0]]][0]
        for c in cmds:
            if not all(c.get(q) for q in v): continue
            u=tuple(next(iter(c[q])) for q in v)
            if not all(read[p] in S for p in u): continue
            if color.get(u)==1: return True
            if u not in color and dfs(u): return True
        color[v]=2; return False
    return dfs(tuple(starts))
def machine(rnd,nq,branch):
    """delta[q,x] = list of (q',x',d); branch = largest number of transitions"""
    return {(q,x):[(rnd.randrange(nq),rnd.randrange(2),rnd.choice((-1,0,1))) for _ in range(rnd.choice(branch))] for q in range(nq) for x in (0,1)}
def steps(D,n,conf):
    q,p,t=conf; out=[]
    for q2,x2,d in D[q,t[p]]:
        if 0<=p+d<n: out.append((q2,p+d,t[:p]+(x2,)+t[p+1:]))
    return out
def tokens(conf): q,p,t=conf; return [('H',q,p)]+[('C',i,x) for i,x in enumerate(t)]
def all_tokens(nq,n): return [('H',q,p) for q in range(nq) for p in range(n)]+[('C',i,x) for i in range(n) for x in (0,1)]
def trans_cmd(nq,n,q,p,x,e,src,tgt):
    q2,x2,d=e; c={}
    for t in all_tokens(nq,n):
        if t[0]=='H': u=('H',q2,p+d) if t[1:]==(q,p) else None
        elif t[1]==p: u=('C',p,x2) if t[2]==x else None
        else: u=t
        if u: c[src,t]={(tgt,u)}
    return c
def injective(c):
    v=[next(iter(s)) for s in c.values()]; return len(v)==len(set(v)) and all(len(s)==1 for s in c.values())
def row_e(rnd,count):
    res=collections.Counter()
    for _ in range(count):
        nq=rnd.choice((2,3,4)); n=rnd.choice((1,2,3,4)); D=machine(rnd,nq,(0,1,1,1,1)); init=(0,rnd.randrange(n),tuple(rnd.randrange(2) for _ in range(n)))
        seen=set(); c=init
        while c is not None and c not in seen: seen.add(c); s=steps(D,n,c); c=s[0] if s else None
        forever=c is not None
        T=tokens(init); Q=[('h',t) for t in T]+[('w',t) for t in all_tokens(nq,n)]; read={q:q[0] for q in Q}
        C=[{('h',t):{('w',t)} for t in T}]
        for (q,x),l in D.items():
            for p in range(n):
                for e in l:
                    if 0<=p+e[2]<n: C.append(trans_cmd(nq,n,q,p,x,e,'w','w'))
        assert all(injective(c) for c in C)
        ref={'h':[{'w'}],'w':[{'w'}]}
        w,wide=beliefs_win(read,C,ref,frozenset(('h',t) for t in T)); assert wide<=1
        assert w==separate_runs(read,C,ref,[('h',t) for t in T])==forever
        res[forever]+=1; res['longest run']=max(res['longest run'],len(seen))
    return dict(res)
def row_f(rnd,count):
    res=collections.Counter()
    for _ in range(count):
        nq=rnd.choice((2,3,4)); n=rnd.choice((1,2,3)); D=machine(rnd,nq,(0,1,1,1,1)); acc={nq-1}; init=(0,rnd.randrange(n),tuple(rnd.randrange(2) for _ in range(n)))
        seen=set(); c=init; ok=False
        while c is not None and c not in seen:
            seen.add(c)
            if c[0] in acc: ok=True; break
            s=steps(D,n,c); c=s[0] if s else None
        A=all_tokens(nq,n); h0=('H',init[0],init[1])
        silent=[{t:(h0 if t[0]=='H' else ('C',t[1],init[2][t[1]])) for t in A}]
        for (q,x),l in D.items():
            for p in range(n):
                for e in l:
                    if 0<=p+e[2]<n: silent.append({k[1]:next(iter(v))[1] for k,v in trans_cmd(nq,n,q,p,x,e,'o','o').items()})
        last={t for t in A if t[0]=='C' or t[1] in acc}
        def reach(B0):
            todo=[frozenset(B0)]; vis=set(todo)
            while todo:
                B=todo.pop()
                if B<=last: return True
                for c in silent:
                    if all(t in c for t in B):
                        E=frozenset(c[t] for t in B)
                        if E not in vis: vis.add(E); todo.append(E)
            return False
        full=reach(A); assert full==ok, (D,init)
        ret=rnd.choice([t for t in A if t[0]=='H']); assert not ok or reach({ret})   # after the return the same word still works
        res[ok]+=1
    return dict(res)
def atm_forever(D,U,n,init):
    """U[q]: universal.  Universal states need both branches 0 and 1.  Acceptance = can continue forever."""
    succ={}; todo=[init]
    while todo:
        c=todo.pop()
        if c in succ: continue
        q,p,t=c; l=D[q,t[p]]; br=[]
        for e in l: br.append((e[0],p+e[2],t[:p]+(e[1],)+t[p+1:]) if 0<=p+e[2]<n else None)
        succ[c]=(U[q],br); todo+=[b for b in br if b]
    W=set(succ)
    while True:
        bad=[c for c in W if not ((len(succ[c][1])==2 and all(b in W for b in succ[c][1])) if succ[c][0] else any(b in W for b in succ[c][1]))]
        if not bad: return init in W
        W.difference_update(bad)
def rows_bce2(rnd,count):
    res=collections.Counter()
    for _ in range(count):
        nq=rnd.choice((2,3)); n=rnd.choice((1,2,3)); U=[rnd.random()<.5 for _ in range(nq)]
        D={(q,x):[(rnd.randrange(nq),rnd.randrange(2),rnd.choice((-1,0,1))) for _ in range(2 if U[q] and rnd.random()<.85 else rnd.choice((0,1,1,2)))] for q in range(nq) for x in (0,1)}
        init=(0,rnd.randrange(n),tuple(rnd.randrange(2) for _ in range(n))); a=atm_forever(D,U,n,init)
        T=tokens(init); A=all_tokens(nq,n); h0=T[0]
        def base():
            C=[{('h',t):{('a',t)} for t in T}]
            for (q,x),l in D.items():
                for p in range(n):
                    for i,e in enumerate(l):
                        if 0<=p+e[2]<n:
                            for s in 'ab':
                                for g in 'ab':
                                    if U[q] and g!='ab'[i]: continue
                                    C.append(trans_cmd(nq,n,q,p,x,e,s,g))
            return C
        H=frozenset(('h',t) for t in T)
        # row b: one-command reset, three readings
        C=base(); C.append({(s,t):{('h',h0 if t[0]=='H' else ('C',t[1],init[2][t[1]]))} for s in 'ab' for t in A})
        Q=[('h',t) for t in T]+[(s,t) for s in 'ab' for t in A]; read={q:q[0] for q in Q}
        b=beliefs_win(read,C,{'h':[{'a'}],'a':[{'a'},{'b'},{'h'}],'b':[{'a'},{'b'},{'h'}]},H)[0]; assert b==a
        # row c: partial injections, reset by a path of moves through n further readings
        C=base(); nx=lambda i:('e%d'%i) if i<n else 'h'
        for s in 'ab':
            for q in range(nq):
                for p in range(n): C.append({(s,t):{(nx(0),h0 if t[0]=='H' else t)} for t in A if t[0]=='C' or t[1:]==(q,p)})
        for i in range(n):
            for x in (0,1):
                c={}
                for t in A:
                    u=t if not(t[0]=='C' and t[1]==i) else (('C',i,init[2][i]) if t[2]==x else None)
                    if u and (i<n-1 or u in T): c['e%d'%i,t]={(nx(i+1),u)}
                C.append(c)
        assert all(injective(c) for c in C)
        Q=Q+[('e%d'%i,t) for i in range(n) for t in A]; read={q:q[0] for q in Q}
        ref={'h':[{'a'}],'a':[{'a'},{'b'},{'e0'}],'b':[{'a'},{'b'},{'e0'}]}; ref.update({'e%d'%i:[{nx(i+1)}] for i in range(n)})
        assert beliefs_win(read,C,ref,H)[0]==a
        # row e'': one request per reading, a universal step is one command with two visible outcomes
        C=[{('h',t):{('a',t)} for t in T}]
        for (q,x),l in D.items():
            for p in range(n):
                for s in 'ab':
                    good=[e for e in l if 0<=p+e[2]<n]
                    if U[q]:
                        if len(l)==2 and len(good)==2:
                            c0=trans_cmd(nq,n,q,p,x,l[0],s,'a'); c1=trans_cmd(nq,n,q,p,x,l[1],s,'b'); C.append({k:c0[k]|c1[k] for k in c0})
                    else: C+= [trans_cmd(nq,n,q,p,x,e,s,'a') for e in good]
        Q=[('h',t) for t in T]+[(s,t) for s in 'ab' for t in A]; read={q:q[0] for q in Q}
        assert beliefs_win(read,C,{'h':[{'a'}],'a':[{'a','b'}],'b':[{'a','b'}]},H)[0]==a
        res[a]+=1
    return dict(res)
if __name__=="__main__":
    rnd=random.Random(20270101)
    print("row e (deterministic machine, partial injections, two readings, one request each):",row_e(rnd,3000))
    print("row f (silent words, machine must reach its accepting state):",row_f(rnd,3000))
    print("rows b, c, e'' (alternating machines):",rows_bce2(rnd,500))
