"""Cover counts. (1) Seven crossings table. (2) SAT with lazy clauses: M sheets on complete digraph with exits."""
import itertools, numpy as np, sys, time
ar=[('S','A'),('A','S'),('A','B'),('B','C'),('C','S'),('C','A'),('C','G')]
V='SABCG'
# signed records
recs=[]
def go(v,r):
    if v=='G':
        if len(r)==7: recs.append(tuple(r))
        return
    if len(r)==7: return
    for i,(a,b) in enumerate(ar):
        if a==v: go(b,r+[(i,1)])
        if b==v and a!='G' : go(a,r+[(i,-1)])
go('S',[])
neg=[sum(s<0 for _,s in r) for r in recs]; print(len(recs),[neg.count(k) for k in range(7)],[ [i+1 for i,_ in r] for r in recs if all(s>0 for _,s in r)])
def stations(r):
    v='S';o=[]
    for i,s in r: v=ar[i][1] if s>0 else ar[i][0]; o.append(v)
    return o
ST=[stations(r) for r in recs]; good=neg.index(0)
def table(M,perms):
    """min survivors per number of reads over perms triples"""
    best={}
    P=np.array(perms) # T x 3 x M
    T=len(P); inv=np.argsort(P,axis=2); mapi={1:0,4:1,5:2}
    sh=np.zeros((len(recs),7,T),dtype=np.int8)
    for k,r in enumerate(recs):
        c=np.zeros(T,dtype=int)
        for t,(i,s) in enumerate(r):
            if i in mapi: c=(P if s>0 else inv)[np.arange(T),mapi[i],c]
            sh[k,t]=c
    eq=np.zeros((len(recs),7,T),bool)
    for k in range(len(recs)):
        for t in range(7): eq[k,t]=(ST[k][t]==ST[good][t])&(sh[k,t]==sh[good,t])
    for sub in range(64):
        ts=[t for t in range(6) if sub>>t&1]+[6]
        n=eq[:,ts].all(axis=1).sum(axis=0).min(); best[len(ts)]=min(best.get(len(ts),999),int(n))
    return [best[k] for k in range(1,8)]
for M in(1,2,3,4):
    S=list(itertools.permutations(range(M))); print('all',M,table(M,list(itertools.product(S,repeat=3))))
for M in(3,4,5,6,7):
    S=[tuple((i+a)%M for i in range(M)) for a in range(M)]; print('cyc',M,table(M,list(itertools.product(S,repeat=3))))
S=[tuple(i^a for i in range(4)) for a in range(4)]; print('xor',table(4,list(itertools.product(S,repeat=3))))
print('five',table(5,[((4,1,2,3,0),(3,2,4,1,0),(3,2,0,1,4))]))
