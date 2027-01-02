import sys,time,random,io,contextlib
from wit import *
def go(names,T,seed,solver='glucose4'):
    m=M(names,seed,solver); o,arms=find_tripod(m.g[0]); hx=[0,1,2,3,4,5]
    extra=[]; rest=(0,)*(m.N-2)
    for t,h in enumerate(hx):
        extra.append([m.L[(o,h)+rest]])
        for k in range(3):
            if t%2==0: extra.append([m.L[(arms[k],h)+rest]])
            else: extra.append([m.L[(arms[k],h)+rest]] if k!=(t//2)%3 else [-m.R[0,1,arms[k],h]])
    for c in extra: m.solver.add_clause(c)
    t0=time.time(); res={}; n=0; uns=False
    while time.time()-t0<T:
        n+=1
        # interruptible
        if not m.solver.solve(): uns=True; break
        md=m.solver.get_model(); bad,out=m.analyse(md)
        if bad:
            for c in bad: m.solver.add_clause(c)
            continue
        m.solver.add_clause([(-v if md[v-1]>0 else v) for v in m.R.values()])
        for ch,ori,V in out:
            if not ori and (ch not in res or (len(out),V)<res[ch][:2]): res[ch]=(len(out),V,m.rules(md))
        try: m.solver.set_phases([v if m.rng.random()<0.5 else -v for v in m.R.values()])
        except Exception: pass
    return res,n,uns
if __name__=='__main__':
    seed=int(sys.argv[1]); T=float(sys.argv[2]); tot=float(sys.argv[3]); rng=random.Random(seed); t0=time.time(); best={}
    G1=['K2,3','K1,3','T2','K2,4','X6:01.02.03.14.24.35.45','X5:01.02.03.14.24','X7:01.02.03.14.25.36','X6:01.02.03.14.24.35','X8:01.02.03.14.25.36.47.57.67','C6','X6:01.02.03.34.45.51']
    G2=['H','H032','H033','H021+','H022','H042+022','H042+022+242','H012','H022+352','H0x1','H0x1+2x1+4x1','H132','H132+352+512']
    G2=[g.rstrip('+') for g in G2]
    G3=['P2','P3','P4','C4','C5','C6','K1,3','K2,3','K2,4','H032','P5','K3,3']
    while time.time()-t0<tot:
        names=[rng.choice([g for g in G1 if g!='C6']),rng.choice(G2),rng.choice(G3)]
        r,n,u=go(names,T,rng.randrange(10**6))
        for ch,(c,V,ru) in r.items():
            if ch not in best or (c,V)<best[ch][:2]:
                best[ch]=(c,V); print(round(time.time()-t0),names,'chi',ch,'comps',c,'V',V,'unsat' if u else '',ru if ch>=-3 else '',flush=True)
    print('done',best)
