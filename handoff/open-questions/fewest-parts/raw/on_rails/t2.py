import sys,random,itertools,time
from check import check
import lane_bars as lb
g,n,seed,d=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
rng=random.Random(seed)
edges=[e for e in itertools.combinations(range(n),2) if rng.random()<d]
M=lb.Machine(n,edges,g)
print('x',M.xt,'y',M.yt,'rest',M.rest,'sparse',len(M.sparse),'na nb',M.na,M.nb,'digits',M.digits,'levels',len(M.levels),'size',M.size)
if M.size[0]*M.size[1]*M.size[2]<1.5e8:
    legal,label,names=M.names(); check(legal,label,names,n,edges)
