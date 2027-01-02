# Lift. Second solver, and a drawing of the grooves. Run: python lift_check.py data/lift_35.txt
# independent check of a LIFT design: plain breadth-first search written separately from lift.cpp
import sys
from collections import deque
from itertools import product
L=open(sys.argv[1]).read().split('\n');P,A,Z=map(int,L[0].split());posts=[tuple(l.split()) for l in L[1:1+P]]
def level_runs(i,z,a):
    h=posts[i][0];out=set();b=a
    for _ in range(A-1):
        if h[z*A+b]!='1':break
        b=(b+1)%A;out.add(b)
    b=a
    for _ in range(A-1):
        b2=(b-1)%A
        if h[z*A+b2]!='1':break
        b=b2;out.add(b)
    return out-{a}
def up(z,t):return all(posts[i][1][z*A+t[i]]=='1' for i in range(P))
def moves(s):
    z,t=s
    for i in range(P):
        for b in level_runs(i,z,t[i]):yield (z,t[:i]+(b,)+t[i+1:]),'t'
    y=z
    while up(y,t):
        y+=1
        if y==Z:yield 'OUT','l';break
        yield (y,t),'l'
    y=z
    while y>0 and up(y-1,t):
        y-=1;yield (y,t),'l'
s=(0,(0,)*P);D={s:0};q=deque([s]);best=None
while q:
    u=q.popleft()
    if u=='OUT':best=D[u];continue
    for v,_ in moves(u):
        if v not in D:D[v]=D[u]+1;q.append(v)
print('independent search:',best,'moves;',len(D)-1,'of',Z*A**P,'positions reachable')
for i in range(P):
    print('post','ABC'[i]);h,v=posts[i]
    for z in range(Z-1,-1,-1):
        print('   '+''.join(('|' if v[z*A+a]=='1' else ' ')+'   ' for a in range(A)));print('   '+''.join('o'+('---' if h[z*A+a]=='1' else '   ') for a in range(A)))
