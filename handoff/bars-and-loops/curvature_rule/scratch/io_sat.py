# SAT: NPC rule on n switches with walls H (dir 0) and K (dir 1) that osculate at 0 and cross at some square
import sys, itertools, time
from pysat.solvers import Cadical153
from spec import npc, interosc, euler, comps, walls
def run(n,L1,L2,lim=1,maxr=None):
    N=1<<n; top=N
    r=[v+1 for v in range(N)]; cl=[]
    def new():
        nonlocal top
        top+=1; return top
    for v in range(N):
        for i,j,k in itertools.combinations(range(n),3):
            a,b,c=1<<i,1<<j,1<<k
            # v opposite corner v^a^b^c missing
            cl.append([-r[v],-r[v^a],-r[v^b],-r[v^c],-r[v^a^b],-r[v^a^c],-r[v^b^c],r[v^a^b^c]])
    cl+=[[r[0]],[r[1]],[r[2]],[-r[3]]]
    def wall(i,L):
        # layered reachability of edges of direction i, starting from edge at 0
        b=1<<i; base=[v for v in range(N) if not v&b]
        cur={v:None for v in base}
        lay=[{0:new()}]
        cl.append([lay[0][0]])
        for t in range(L):
            prev=lay[-1]; nx={}
            for v in base:
                src=[u for u in [v]+[v^(1<<j) for j in range(n) if j!=i] if u in prev]
                if not src: continue
                y=new(); nx[v]=y
                cl.append([-y]+[prev[u] for u in src]); cl.append([-y,r[v]]); cl.append([-y,r[v^b]])
            lay.append(nx)
        return lay[-1]
    h=wall(0,L1); k=wall(1,L2)
    sq=[]
    for v in range(N):
        if v&3: continue
        y=new(); ok=True
        for w in (r[v],r[v^1],r[v^2],r[v^3]): cl.append([-y,w])
        hh=[h[u] for u in (v,) if u in h]; kk=[k[u] for u in (v,) if u in k]
        if not hh or not kk: continue
        cl.append([-y]+hh); cl.append([-y]+kk); sq.append(y)
    cl.append(sq)
    if maxr:
        from pysat.card import CardEnc, EncType
        enc=CardEnc.atmost(lits=r,bound=maxr,top_id=top,encoding=EncType.seqcounter); cl+=enc.clauses
    t=time.time()
    with Cadical153(bootstrap_with=cl) as s:
        c=0
        while c<lim and s.solve():
            m=s.get_model(); R=[v for v in range(N) if m[v]>0]
            io,cnt=interosc(n,R)
            print('FOUND n',n,len(R),R,'npc',npc(n,R),'walls',cnt,'chi',euler(n,R),'comps',comps(n,R),'io',io,round(time.time()-t,2),flush=True)
            s.add_clause([-m[v] for v in range(N)]); c+=1
        if c==0: print('none n',n,L1,L2,round(time.time()-t,2),flush=True)
if __name__=='__main__':
    a=list(map(int,sys.argv[1:])); run(a[0],a[1],a[2],a[3] if len(a)>3 else 1,a[4] if len(a)>4 else None)
