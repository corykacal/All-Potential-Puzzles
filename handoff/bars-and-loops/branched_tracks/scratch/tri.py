import sys
sys.path.insert(0,'/home/user/swarm/branched_tracks/lab')
from test_branched_tracks import *
W5=(5,[(0,1),(1,2),(2,3),(3,0),(0,4),(1,4),(2,4),(3,4)])
K5=(5,list(combinations(range(5),2)))
K6=(6,list(combinations(range(6),2)))
OCT=(6,[e for e in combinations(range(6),2) if e not in ((0,1),(2,3),(4,5))])
DIAM=(4,[(0,1),(1,2),(2,3),(3,0),(0,2)])
for name,g in dict(RING3=RING3,DIAM=DIAM,K4=K4,BOWTIE=BOWTIE,W5=W5,K5=K5,OCT=OCT,K6=K6).items():
    b=Bars(Machine([g]),split=False)
    s=bar_space(b)
    l,h=shape(*s)
    print(name,len(s[0]),'loops of the row',h.values(),'loops of the graph',len(g[1])-g[0]+1)
