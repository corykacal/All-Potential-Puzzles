"""For every digraph in a file: a three-tilt certificate and a cell-by-cell check. Reports how many in-plane arcs are needed."""
import sys,time
from collections import Counter
import t1f
from cells import good
def maximal(n,R):
    o=[i for i in range(n) if bin(R[i]).count('1')<3]; d=[sum(r>>j&1 for r in R) for j in range(n)]
    return all(R[u]>>v&1 for u in o for v in range(n) if v!=u and d[v]<3)
def certify(n,arcs,verify=True,kmax=12):
    for k in range(kmax+1):
        c=t1f.solve(n,arcs,free=k>0,maxfree=k or None)
        if c is None: continue
        if not verify: return k,c
        if good(n,arcs,c)[0]: return k,c
        if k==0: return -1,c
    return None,None
if __name__=="__main__":
    n=int(sys.argv[1]); cnt=Counter(); t=time.time(); hard=[]; tot=0
    part=(int(sys.argv[3]),int(sys.argv[4])) if len(sys.argv)>3 else (0,1)
    for q,l in enumerate(open(sys.argv[2])):
        if q%part[1]!=part[0]: continue
        R=list(map(int,l.split())); tot+=1
        if not maximal(n,R): cnt['not maximal']+=1; continue
        arcs=[(i,j) for i in range(n) for j in range(n) if R[i]>>j&1]
        k,c=certify(n,arcs); cnt[k]+=1
        if k!=0: hard.append((k,R))
    print(n,sys.argv[2],part,'digraphs',tot,dict(cnt),round(time.time()-t,1),'s',flush=True)
    for h in hard[:400]: print('  hard',h)
