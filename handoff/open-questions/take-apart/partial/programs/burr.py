import sys,time
sys.path.insert(0,'lab/apart')
from solve import *
def piece(code,swap=False,L=6):
    o=(L-6)//2
    b=code.replace(' ','')
    c=[]
    top=[(x,y) for y in (0,1) for x in range(1,5)]
    low=[(x,y) for y in ((1,0) if swap else (0,1)) for x in (2,3)]
    for (x,y),v in zip(top,b[:8]):
        if v=='1': c.append((x+o,y,1))
    for (x,y),v in zip(low,b[8:]):
        if v=='1': c.append((x+o,y,0))
    for y in (0,1):
        c+=[(x,y,z) for z in (0,1) for x in list(range(0,o+1))+list(range(L-1-o,L))]
        c+=[(1+o,y,0),(4+o,y,0)]
    return sorted(c)
def target(L=6):
    o=(L-6)//2; h=(L-2)//2  # beams 2x2xL centred; pairs spaced 2 apart
    full=set()
    m=L//2
    for a in range(L):
        for u in (m-1,m):
            for v in (m-2,m-1,m,m+1):
                full|={(a,v,u),(u,a,v),(v,u,a)}
    return full
if __name__=='__main__':
    full=target()
    print(len(full))
    must,may=outline(full,[])
    print(len(must),len(may))
    may2=[c for c in full if sum(1<=v<=4 for v in c)==3 and sum(2<=v<=3 for v in c)>=2]
    print(len(may2))
    codes=["0000 0000 00 11","0000 1000 01 11","1001 1001 11 11","0010 0000 00 11","0001 1100 00 11","0100 0000 00 11"]
    for sw in (False,True):
        parts={chr(65+i):piece(c,sw) for i,c in enumerate(codes)}
        print([connected(p) for p in parts.values()],[len(p) for p in parts.values()])
        t=time.time()
        ways=assemblies(parts,sorted(full-set(may2)),sorted(may2))
        print(sw,len(ways),time.time()-t)
        for w in ways:
            P=Puzzle(w)
            s=P.levels()
            if s: print(s,P.exits(P.full)[0])
