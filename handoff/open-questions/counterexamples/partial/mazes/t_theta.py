from core import *
from t_rest import graph,core2,smooth
S=[tuple(map(int,l.split())) for l in open('c344.out') if len(l.split())==3 and l[0].isdigit()]
from collections import Counter
c=Counter()
for a,b,R in S:
    F=lambda m,h:{(i//4,i%4) for i in range(4*h) if m>>i&1}
    P=legal([3,4,4],{(0,1):F(a,3),(0,2):F(b,3),(1,2):F(R,4)});B=betti(P)
    G=smooth(core2(graph(P)));sq=len(cubes(P))>2
    c[tuple(B),tuple(sorted(d for _,d in G.degree())) if not sq else 'has squares',all(not loose(F(m,h),h,4) for m,h in((a,3),(b,3),(R,4)))]+=1
print(c)
