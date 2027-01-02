import sys,time,random
from wit import *
from pysat.card import CardEnc, EncType
def curv(m,total,maxdeg=6,mode='eq'):
    H=[]
    for p in m.pts:
        mv=[m.cellv[m.ed(p,i,y)] for i in range(m.N) for y in m.adj[i][p[i]]]
        if len(mv)<5: continue
        for d in range(5,min(maxdeg,len(mv))+1):
            h=m.new(); H.append(h)
            for T in combinations(mv,d): m.solver.add_clause([-x for x in T]+[h])
            # h -> at least d moves: every subset of size len-d+1 has one
            if mode=='eq':
                for T in combinations(mv,len(mv)-d+1): m.solver.add_clause([-h]+list(T))
        if len(mv)>maxdeg:
            for T in combinations(mv,maxdeg+1): m.solver.add_clause([-x for x in T])
    f=CardEnc.equals if mode=='eq' else CardEnc.atmost
    c=f(lits=H,bound=total,top_id=m.cnt,encoding=EncType.seqcounter)
    m.cnt=max(m.cnt,c.nv)
    for x in c.clauses: m.solver.add_clause(x)
def go(names,T,seed,total,solver='glucose4',maxdeg=6,stop=True):
    m=M(names,seed,solver); curv(m,total,maxdeg)
    t0=time.time(); res={}; n=0
    while time.time()-t0<T:
        n+=1
        m.solver.conf_budget(60000)
        r=m.solver.solve_limited()
        if r is None: return res,n,'budget'
        if not r: return res,n,'unsat'
        md=m.solver.get_model(); bad,out=m.analyse(md)
        if bad:
            for c in bad: m.solver.add_clause(c)
            continue
        m.solver.add_clause([(-v if md[v-1]>0 else v) for v in m.R.values()])
        for ch,ori,V in out:
            if not ori and (ch not in res or (len(out),V)<res[ch][:2]): res[ch]=(len(out),V,m.rules(md))
        if stop and any(c==1 for c,_,_ in res.values()): return res,n,'found'
        try: m.solver.set_phases([v if m.rng.random()<0.5 else -v for v in m.R.values()])
        except Exception: pass
    return res,n,'time'
if __name__=='__main__':
    seed=int(sys.argv[1]); T=float(sys.argv[2]); tot=float(sys.argv[3]); total=int(sys.argv[4]); lists=sys.argv[5:]; rng=random.Random(seed); t0=time.time(); best={}; log={}
    while time.time()-t0<tot:
        names=[rng.choice(l.split('/')) for l in lists]
        t1=time.time(); r,n,u=go(names,T,rng.randrange(10**6),total)
        log[u]=log.get(u,0)+1
        for ch,(c,V,ru) in r.items():
            if ch not in best or (c,V)<best[ch][:2]:
                best[ch]=(c,V); print('   ***',round(time.time()-t0),names,'chi',ch,'comps',c,'V',V,ru,flush=True)
    print('done',best,log)
