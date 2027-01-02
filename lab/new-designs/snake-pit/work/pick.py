import sys; sys.path.insert(0,'..'); from solve import *
def canons(*a): return tuple(canon(tuple(x)) for x in a)
B={2:([(10,11),(20,21)],canons([0,1,12,13,14,15,2],[5,4,3,18,19,20],[8,9,6,7,10])),
   3:([(17,18),(18,19),(20,21)],canons([11,12,1,0,5,4,21],[10,7,6,9,8,23],[16,15,2,3,18]))}
for k,(st,s0) in B.items():
    f=moves(graph(st)); R=region(f,s0); d=to_goal(f,R)
    print(k,len(R),d[s0],sum(won(s) for s in R),'avg choices',sum(len(f(s)) for s in R)/len(R)); from collections import Counter
    c=[(sum(a in MID and b in MID for a,b in zip(p,p[1:])),d[s],i) for s in R for i,p in enumerate(s)]
    print(sorted(Counter((a,i,x) for a,x,i in c if a>=4 and x>=12).items())[-40:])
    print([s for s in R if won(s)])
