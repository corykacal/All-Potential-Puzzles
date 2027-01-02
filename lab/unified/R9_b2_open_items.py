"""Referee R9. Checks for the short answers to the items listed as open in B2/NOTE.md section 8.
1. Two commands are as hard as many: binary selection and erasure of the command index (partial injections stay partial injections).
2. Exact return at EVERY reading (not only home), strongly connected reference: the online game equals one global choice of maps.
3. That problem contains graph colouring: 3 colours with one known hidden state, 4 colours with commuting shifts of {1,2} x Z_2."""
import random, itertools, collections, sys
from R9_machines import beliefs_win, injective
sys.setrecursionlimit(10000)
def rand_inj(rnd,n,p):
    v=list(range(n)); rnd.shuffle(v); return {i:{v[i]} for i in range(n) if rnd.random()<p}
def two(read,C,ref):
    L=max(1,(len(C)-1).bit_length()); A={}; B={}; R={}; rd={}
    for o,menu in ref.items():
        T=[next(iter(S)) for S in menu]; R['S',o]=[{('B',o,t,0)} for t in T]; assert len(T)<=2
        for q in (q for q in read if read[q]==o):
            rd['S',q]=('S',o)
            for X,t in zip((A,B),T): X['S',q]={('B',o,t,q,())}
            for t in T:
                for j in range(L+1):
                    R['B',o,t,j]=[{('B',o,t,j+1)}] if j<L else [{('E',t,L)}]
                    for w in itertools.product((0,1),repeat=j):
                        s=('B',o,t,q,w); rd[s]=('B',o,t,j)
                        if j<L: A[s]={('B',o,t,q,w+(0,))}; B[s]={('B',o,t,q,w+(1,))}
                        else:
                            i=int(''.join(map(str,w)),2)
                            if i<len(C) and q in C[i] and read[next(iter(C[i][q]))]==t: A[s]={('E',next(iter(C[i][q])),w)}
    for q in read:
        for j in range(1,L+1):
            R['E',read[q],j]=[{('E',read[q],j-1) if j>1 else ('S',read[q])}]
            for w in itertools.product((0,1),repeat=j):
                s=('E',q,w); rd[s]=('E',read[q],j); (B if w[-1] else A)[s]={('E',q,w[:-1]) if j>1 else ('S',q)}
    return rd,[A,B],R
def online(read,C,ref,h):
    """pi[o] = tuple of images of the home states, fixed at the first visit; gfp over (reading, assignment so far)"""
    H=tuple(q for q in read if read[q]==h); opt={}; start=(h,((h,H),)); todo=[start]
    while todo:
        z=todo.pop()
        if z in opt: continue
        o,asg=z; d=dict(asg); rows=[]
        for S in ref[o]:
            t=next(iter(S)); row=[]
            for c in C:
                if all(q in c for q in d[o]):
                    im=tuple(next(iter(c[q])) for q in d[o])
                    if all(read[p]==t for p in im) and d.get(t,im)==im: e=dict(d); e[t]=im; row.append((t,tuple(sorted(e.items(),key=str))))
            rows.append(row); todo+=row
        opt[z]=rows
    W=set(opt)
    while True:
        bad=[z for z in W if any(not any(u in W for u in r) for r in opt[z])]
        if not bad: return start in W
        W.difference_update(bad)
def offline(read,C,ref,h):
    H=tuple(q for q in read if read[q]==h); O=[o for o in ref if o!=h]; F={o:[q for q in read if read[q]==o] for o in ref}
    for ch in itertools.product(*[itertools.product(F[o],repeat=len(H)) for o in O]):
        d=dict(zip(O,ch)); d[h]=H
        if all(any(all(c.get(q)=={p} for q,p in zip(d[o],d[next(iter(S))])) for c in C) for o in ref for S in ref[o]): return True
    return False
if __name__=="__main__":
    rnd=random.Random(11); res=collections.Counter()
    for _ in range(4000):
        n=rnd.randint(2,6); k=rnd.randint(1,min(3,n)); r=[i if i<k else rnd.randrange(k) for i in range(n)]; rnd.shuffle(r); read=dict(enumerate(r))
        C=[rand_inj(rnd,n,rnd.choice((.5,.8,1))) for _ in range(rnd.randint(2,7))]; ref={o:[{t} for t in rnd.sample(range(k),rnd.randint(1,min(2,k)))] for o in range(k)}
        H=frozenset(q for q in read if read[q]==0); a=beliefs_win(read,C,ref,H)[0]; rd,D,R=two(read,C,ref)
        assert all(injective(c) for c in D); b=beliefs_win(rd,D,R,frozenset(('S',q) for q in H))[0]; assert a==b; res[a]+=1
    print("1. many partial injections against the two-command version:",dict(res))
    res=collections.Counter()
    for _ in range(4000):
        k=rnd.randint(2,4); sizes=[rnd.randint(1,2)]+[rnd.randint(1,3) for _ in range(k-1)]; read={}; 
        for o,s in enumerate(sizes):
            for i in range(s): read[o,i]=o
        Q=list(read); C=[{q:{rnd.choice(Q)} for q in Q if rnd.random()<.75} for _ in range(rnd.randint(2,9))]
        ref={o:{(o+1)%k} for o in range(k)}; 
        for _ in range(rnd.randrange(4)): ref[rnd.randrange(k)].add(rnd.randrange(k))
        ref={o:[{t} for t in sorted(s)] for o,s in ref.items()}; a=online(read,C,ref,0); assert a==offline(read,C,ref,0); res[a]+=1
    print("2. exact return at every reading, online game against one global assignment:",dict(res))
    res=collections.Counter()
    for _ in range(300):
        nv=rnd.randint(3,6); E=[e for e in itertools.combinations(range(nv),2) if rnd.random()<rnd.choice((.6,.9,1))]
        for v in range(nv-1):
            if (v,v+1) not in E: E.append((v,v+1))
        for col,V in ((3,None),(4,[(0,1),(1,0),(1,1)])):
            truth=any(all(x[u]!=x[v] for u,v in E) for x in itertools.product(range(col),repeat=nv)); ref={v:[] for v in range(nv)}; ref['h']=[{0}]; ref[0].append({'h'}); C=[]
            for u,v in E: ref[u].append({v}); ref[v].append({u})
            if col==3:
                read={('h',0):'h',**{(v,a):v for v in range(nv) for a in range(3)}}
                C+= [{('h',0):{(0,a)}} for a in range(3)]+[{(0,a):{('h',0)}} for a in range(3)]
                C+= [{(u,a):{(v,b)}} for e in E for u,v in (e,e[::-1]) for a in range(3) for b in range(3) if a!=b]
            else:
                read={(v,i,x):v for v in ['h']+list(range(nv)) for i in (0,1) for x in (0,1)}
                sh=lambda u,v,w:{(u,i,x):{(v,i,x^w[i])} for i in (0,1) for x in (0,1)}
                C+= [sh(a,b,w) for a,b in (('h',0),(0,'h')) for w in [(0,0)]+V]+[sh(u,v,w) for e in E for u,v in (e,e[::-1]) for w in V]
            if col==3: assert offline(read,C,ref,'h')==truth
            if nv==3: assert online(read,C,ref,'h')==truth
            res[col,truth]+=1
    print("3. colouring reductions (colours, colourable):",dict(res))
