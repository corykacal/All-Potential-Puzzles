# number of ways to cut an a x b x c box into k connected parts (not reduced by symmetry)
import sys
from collections import defaultdict
def count(a,b,c,K):
    cells=[(x,y,z) for x in range(a) for y in range(b) for z in range(c)]
    idx={p:i for i,p in enumerate(cells)}
    last=[]
    for (x,y,z) in cells:
        l=idx[(x,y,z)]
        for q in ((x+1,y,z),(x,y+1,z),(x,y,z+1)):
            if q in idx: l=max(l,idx[q])
        last.append(l)
    # state: tuple of (cell,part,comp), opened
    st={((),0):1}
    for i,(x,y,z) in enumerate(cells):
        nb=[idx[q] for q in ((x-1,y,z),(x,y-1,z),(x,y,z-1)) if q in idx]
        new=defaultdict(int)
        for (fr,op),cnt in st.items():
            parts={p for _,p,_ in fr}
            d={c0:(p,co) for c0,p,co in fr}
            opts=list(parts)
            if op<K: opts.append(-1)
            for p in opts:
                # touching comps of part p
                if p==-1:
                    f2=fr+((i,99,99),); o2=op+1
                else:
                    o2=op
                    t={d[n][1] for n in nb if d[n][0]==p}
                    f2=tuple((c0,pp,99 if (pp==p and co in t) else co) for c0,pp,co in fr)+((i,p,99),)
                # drop expired
                keep=[q for q in f2 if last[q[0]]>i]
                ok=True
                kc={q[2] for q in keep}
                gone={(q[1],q[2]) for q in f2 if q[2] not in kc}
                for (gp,gc) in gone:
                    if sum(1 for q in {(q[1],q[2]) for q in f2} if q[0]==gp)>1: ok=False;break
                if not ok: continue
                # a part closed: fine. normalise
                pm={};cm={}
                out=tuple((c0,pm.setdefault(pp,len(pm)),cm.setdefault(co,len(cm))) for c0,pp,co in keep)
                new[(out,o2)]+=cnt
        st=new
    res=[0]*(K+1)
    for (fr,op),cnt in st.items():
        assert fr==()
        res[op]+=cnt
    return res[1:]
if __name__=="__main__":
    a,b,c,K=map(int,sys.argv[1:]); print(a,b,c,count(a,b,c,K),flush=True)
