"""The Fifth Question: full dynamic program over (candidates, switch setting), own rules from the tactile card."""
import heapq, itertools, math
from fractions import Fraction as F
SEC=['H','456','465','546','564','645','654']
card={'H':set(['E'])}
for s in SEC[1:]: card[s]={(i+1,int(c)) for i,c in enumerate(s)}
def engage(sec,tr):
    lo=[x for x in tr if x<=3]; hi=[x for x in tr if x>3]
    c=card[sec]
    if not lo: return 'E' in c
    if not hi: return 'E' not in c
    if len(lo)==1: return (lo[0],({4,5,6}-set(hi)).pop()) in c
    return (({1,2,3}-set(lo)).pop(),hi[0]) not in c
# state bits 0..5 numbers, bit 6 G
def legal(sec,x):
    n=[i+1 for i in range(6) if x>>i&1]
    if x==0: return False
    if not x>>6&1: return True
    if len(n)<=2: return True
    if len(n)>=4: return False
    return engage(sec,n)
LEG=[[legal(s,x) for x in range(128)] for s in SEC]
OPEN=63
def solve(b,a=1,maxq=None,goal='open'):
    """minimax cost. returns value from start for full candidate set. maxq limits informative questions"""
    from functools import lru_cache
    INF=10**9
    @lru_cache(None)
    def V(C,q):
        Cs=[i for i in range(7) if C>>i&1]
        val=[INF]*128; done=[False]*128; h=[]
        def push(x,v):
            if v<val[x]: val[x]=v; heapq.heappush(h,(v,x))
        ok=[all(LEG[i][x] for i in Cs) for x in range(128)]
        for x in range(128):
            if not ok[x]: continue
            if len(Cs)==1 and (goal=='name' or goal=='open' and x==OPEN or goal=='G' and x==64): push(x,0)
            if q==0: continue
            for j in range(7):
                y=x^(1<<j); yes=sum(1<<i for i in Cs if LEG[i][y]); no=C&~yes
                if yes and no: push(x,max(a+V(yes,q-1)[y],b+V(no,q-1)[x]))
        while h:
            v,x=heapq.heappop(h)
            if done[x] or v>val[x]: continue
            done[x]=True
            for j in range(7):
                y=x^(1<<j)
                if ok[y]: push(y,v+a)
        return tuple(val)
    return V(127,maxq if maxq is not None else 6)[64]
print('name,restoreG,open at b=1:',solve(1,goal='name'),solve(1,goal='G'),solve(1))
f=lambda b:min(9+3*b,max(13+b,9+2*b),max(15+b,7+2*b),11+2*b); g=lambda b:min(9+3*b,max(13+b,9+2*b),11+2*b)
for b in [F(x,2) for x in range(0,25)]:
    v,w=solve(b),solve(b,maxq=4)
    assert v==f(b) and w==g(b),(b,v,f(b),w,g(b))
print('price table ok; b=8:',solve(8),solve(8,maxq=4),'three questions:',solve(8,maxq=3)>=10**8)
