"""Compiler written from the text of compact_compiler.md only."""
import itertools as it, subprocess
def lit(v,s): return (v+1) if s else -(v+1)
def split(clauses,N,share=None,raw=True):
    out=[]
    for c in clauses:
        c=list(c)
        while len(c)>3:
            out.append([c[0],c[1],lit(N,1)]); c=[lit(N,0)]+c[2:]; N+=1
        out.append(c)
    return out,N
class Circ:
    """wires: ('y',k) ('z',k) ('g',j) ('c',b). gate: (fn, inputs)"""
    def __init__(s): s.g=[]
    def add(s,fn,*w): s.g.append((fn,w)); return ('g',len(s.g)-1)
NOT=lambda a:1-a; AND=lambda a,b:a&b; OR=lambda a,b:a|b; XOR=lambda a,b:a^b; NAND=lambda a,b:1-(a&b); ONE=lambda:1; ZERO=lambda:0
def machine(n,m,gates,out,order=0,minimal=False,dosplit=True,share=False):
    N=n; x=list(range(n)); cp=[]
    for i in range(m):
        d={}; d['a']=N;N+=1
        for nm in ('y','z','yy','zz'): d[nm]=list(range(N,N+n)); N+=n
        d['g']=list(range(N,N+len(gates))); N+=len(gates); cp.append(d)
    C=[[lit(d['a'],1) for d in cp]]
    for d in cp:
        na=lit(d['a'],0); w=lambda t:d[t[0]][t[1]]
        for k in range(n):
            for p,q in (('y','yy'),('z','zz')):
                C+= [[na,lit(d[p][k],0),lit(d[q][k],1)],[na,lit(d[p][k],1),lit(d[q][k],0)]]
            C+=[[na,lit(d['y'][k],0),lit(d['z'][k],1)],[na,lit(d['y'][k],0),lit(k,1)],[na,lit(k,0),lit(d['z'][k],1)]]
        for j,(fn,ws) in enumerate(gates):
            g=d['g'][j]; cl=[]
            for val in it.product((0,1),repeat=len(ws)):
                if any(t[0]=='c' and t[1]!=v for t,v in zip(ws,val)): continue
                inp=[lit(w(t),1-v) for t,v in zip(ws,val) if t[0]!='c']
                cl.append(inp+[lit(g,fn(*val))])
            if minimal: cl=primes(cl)
            for c in cl:
                c=[na]+c
                if order==1: c=c[1:]+[na]
                if order==2: c=c[::-1]
                if order==3: c=[c[1],na]+c[2:]
                C.append(c)
        if out[0]=='c':
            if not out[1]: C.append([na])
        else: C.append([na,lit(w(out),1)])
    cont=[]
    for i,j in it.combinations(range(m),2):
        for k in range(n):
            cont+=[((i,j,k,0),[lit(cp[i]['a'],0),lit(cp[i]['y'][k],1),lit(cp[j]['a'],0),lit(cp[j]['y'][k],0)]),
                   ((i,j,k,1),[lit(cp[i]['a'],0),lit(cp[i]['z'][k],0),lit(cp[j]['a'],0),lit(cp[j]['z'][k],1)])]
    if share:
        u={}
        for (i,j,k,s),c in cont:
            if (i,k,s) not in u: u[i,k,s]=N;N+=1; C.append([c[0],c[1],lit(u[i,k,s],1)])
            C.append([lit(u[i,k,s],0)]+c[2:])
    else: C+=[c for _,c in cont]
    base=N
    if dosplit: C,N=split(C,N)
    return C,N,base
def primes(cl):
    """minimal equivalent gate clauses by resolution and subsumption, tautologies dropped"""
    S={frozenset(c) for c in cl if not any(-l in c for l in c)}
    ch=True
    while ch:
        ch=False
        for a,b in it.combinations(list(S),2):
            op=[l for l in a if -l in b]
            if len(op)==1:
                r=(a|b)-{op[0],-op[0]}
                if not any(-l in r for l in r) and not any(s<=r for s in S): S.add(r); ch=True
        S={c for c in S if not any(o<c for o in S)}
    return [sorted(c) for c in S]
def run(C,N,queries,lim=12000000,to=280):
    s=f"{N} {len(C)}\n"+"\n".join(" ".join(map(str,[len(c)]+list(c))) for c in C)+f"\n{len(queries)}\n"
    for q in queries: s+=" ".join(map(str,[len(q)]+[t for p in q for t in p]))+"\n"
    return subprocess.run(["nice","-n","10","handoff/open-questions/counterexamples/partial/circuits/cub",str(lim)],input=s,capture_output=True,text=True,timeout=to).stdout.strip().split("\n")
def evalc(gates,out,y,z):
    g=[]; w=lambda t:t[1] if t[0]=='c' else {'y':y,'z':z,'g':g}[t[0]][t[1]]
    for fn,ws in gates: g.append(fn(*[w(t) for t in ws]))
    return w(out)
def faces(n): return [(tuple(int(c==1) for c in F),tuple(int(c>0) for c in F)) for F in it.product((0,1,2),repeat=n)]
