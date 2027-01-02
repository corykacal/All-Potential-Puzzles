import sys; sys.path.insert(0,'repo/lab')
from tilt_cube import *
NAME={TIP:'.tip',DEEP:'.deep',LIGHT:'.light'}
def sd(s): return 'XYZ'[s[0]]+(' true' if s[1]>0 else ' false')
def code(n,s):
    N=n*n; b=[c+n*r for c,r in s[1]]
    return 2*s[0][0]+(s[0][1]>0)+6*(b[0]+N*(b[1]+N*b[2]))
def search(C,kinds,ok,goal):
    st=C.start(); prev={st:None}; q=deque([st])
    while q:
        s=q.popleft()
        if goal and goal(s):
            w=[]
            while prev[s]: s0,k,e=prev[s]; w.append((k,e)); s=s0
            return w[::-1]
        for k,e,t in C.moves(s,kinds):
            if t not in prev and ok(s,t): prev[t]=(s,k,e); q.append(t)
    return set(prev)
def script(w): return '['+', '.join(f'⟨{NAME[k]}, {sd(e)}⟩' for k,e in w)+']'
def loyal(h): return lambda s,t: all(s[1][a]!=h[a] or t[1][a]==h[a] for a in range(3))
free=lambda s,t: True
out=[]
def bits(n,S): return hex(sum(1<<code(n,s) for s in S))
