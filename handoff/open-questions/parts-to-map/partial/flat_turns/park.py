import sys; sys.argv=['x']; exec(open('/tmp/fb.py').read().split("if __name__")[0])
cellsof=[frozenset(p['cells']) for p in pl]
def rule(blocked):
    ok=[not (c&blocked) for c in cellsof]; comp={}; n=0
    for i in range(48):
        if ok[i] and i not in comp:
            st=[i]; comp[i]=n
            while st:
                a=st.pop()
                for s in pl[a]['steps']:
                    b=s['to']
                    if ok[b] and b not in comp: comp[b]=n; st.append(b)
            n+=1
    return comp,n
# orbits of places under the eight symmetries of the board
def key(c): return frozenset(c)
def sym(k,i):
    def f(c):
        x,y=c%7-3,c//7-3
        if k&4: x=-x
        for _ in range(k&3): x,y=-y,x
        return (y+3)*7+x+3
    def g(h):
        x,y=h
        if k&4: x=-x
        for _ in range(k&3): x,y=-y,x
        return round(x,3),round(y,3)
    a=frozenset(f(c) for c in pl[i]['cells']),g(pl[i]['hinge'])
    return next(j for j in range(48) if (frozenset(pl[j]['cells']),tuple(round(v,3) for v in pl[j]['hinge']))==a)
orb={}
for i in range(48): orb.setdefault(min(sym(k,i) for k in range(8)),[]).append(i)
print({k:len(v) for k,v in orb.items()},flush=True)
res={}
for p in orb:
    comp,n=rule(cellsof[p]); r=run(bed(parked=[p]),mode=1,minarc=.02,maxsec=900)
    got={int(q['name']):(q['outer'],q['inner']) for q in r['places']}
    main={}; same=True
    for i in range(48):
        if i in comp:
            o,inn=got[i]
            if len(o)!=1 or len(inn)!=1: same=False; continue
            main.setdefault(comp[i],set()).add((o[0],inn[0]))
        elif got[i][0]: same=False; print('  place the rule forbids is legal?',i,got[i])
    # the same rule class: one component. different rule classes: different components.
    a=[next(iter(v)) for v in main.values()]; same=same and all(len(v)==1 for v in main.values()) and len({q[0] for q in a})==len(a)==n
    extra=[c for k,c in enumerate(r['components']) if k not in {q[0] for q in a}]
    print('parked',p,pl[p]['cells'],'rule classes',n,[sum(v==k for v in comp.values()) for k in range(n)],r['verdict'],'same' if same else 'DIFFERENT',main,'components',len(r['components']),'others',[[[round(v,1) for v in e] for e in c['extent']] for c in extra],r['seconds'],flush=True)
