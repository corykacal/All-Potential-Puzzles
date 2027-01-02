import sys,time,random
from wit import *
from pysat.card import CardEnc, EncType
def addcard(m,K,maxdeg=8):
    H=[]
    for p in m.pts:
        mv=[m.cellv[m.ed(p,i,y)] for i in range(m.N) for y in m.adj[i][p[i]]]
        if len(mv)<5: continue
        h=m.new(); H.append(h)
        for T in combinations(mv,5): m.solver.add_clause([-x for x in T]+[h])
        if len(mv)>maxdeg and len(mv)<14:
            for T in combinations(mv,maxdeg+1): m.solver.add_clause([-x for x in T])
    c=CardEnc.atmost(lits=H,bound=K,top_id=m.cnt,encoding=EncType.seqcounter)
    m.cnt=max(m.cnt,c.nv)
    for x in c.clauses: m.solver.add_clause(x)
def go(names,T,seed,K,solver='glucose4',maxdeg=6,wit=True):
    m=M(names,seed,solver)
    if wit:
        o,arms=find_tripod(m.g[0]); rest=(0,)*(m.N-2)
        for t,h in enumerate(range(6)):
            m.solver.add_clause([m.L[(o,h)+rest]])
            for k in range(3):
                if t%2==0: m.solver.add_clause([m.L[(arms[k],h)+rest]])
                else: m.solver.add_clause([m.L[(arms[k],h)+rest]] if k!=(t//2)%3 else [-m.R[0,1,arms[k],h]])
    addcard(m,K,maxdeg)
    t0=time.time(); res={}; n=0; uns=False
    import threading
    while time.time()-t0<T:
        n+=1
        m.solver.conf_budget(200000) if solver.startswith('glucose') else None
        r=m.solver.solve_limited() if solver.startswith('glucose') else m.solver.solve()
        if r is None: return res,n,'budget'
        if not r: uns=True; break
        md=m.solver.get_model(); bad,out=m.analyse(md)
        if bad:
            for c in bad: m.solver.add_clause(c)
            continue
        m.solver.add_clause([(-v if md[v-1]>0 else v) for v in m.R.values()])
        for ch,ori,V in out:
            if not ori and (ch not in res or (len(out),V)<res[ch][:2]): res[ch]=(len(out),V,m.rules(md))
        try: m.solver.set_phases([v if m.rng.random()<0.5 else -v for v in m.R.values()])
        except Exception: pass
    return res,n,'unsat' if uns else 'time'
if __name__=='__main__':
    seed=int(sys.argv[1]); T=float(sys.argv[2]); tot=float(sys.argv[3]); K=int(sys.argv[4]); rng=random.Random(seed); t0=time.time(); best={}
    G1=['K2,3','T2','K2,4','X6:01.02.03.14.24.35.45','X7:01.02.03.14.25.36','X6:01.02.03.14.24.35','X8:01.02.03.14.25.36.47.57.67','X7:01.02.03.14.25.46.56','X8:01.02.03.14.25.46.56.37']
    G2=['H','H032','H033','H022','H042+022','H042+022+242','H012','H022+352','H0x1','H0x1+2x1+4x1','H132','H132+352+512','H013','H0x2']
    G3=['P3','P4','C4','C5','C6','K1,3','K2,3','K2,4','H032','P5','K3,3','T2']
    while time.time()-t0<tot:
        names=[rng.choice(G1),rng.choice(G2),rng.choice(G3)]
        t1=time.time(); r,n,u=go(names,T,rng.randrange(10**6),K)
        print(names,n,u,round(time.time()-t1,1),sorted(r),flush=True)
        for ch,(c,V,ru) in r.items():
            if ch not in best or (c,V)<best[ch][:2]:
                best[ch]=(c,V); print('   ***',round(time.time()-t0),names,'chi',ch,'comps',c,'V',V,ru if ch>=-3 else '',flush=True)
    print('done',best)
