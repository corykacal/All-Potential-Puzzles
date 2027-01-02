from greedy import *
from fail0 import sub,shrink
bad=lambda n,P,perm: not coh(n,P,perm,greedy(n,P,list(range(n)))) and not coh(n,P,perm,greedy(n,P,perm))
bad1=lambda n,P,perm: not coh(n,P,perm,greedy(n,P,list(range(n))))
for f,lab in ((bad1,'one'),(bad,'both')):
    seen=set()
    for n,perm,P in load('raw/fork_bound/s20.txt'):
        if f(n,P,perm):
            m,P2,pm=shrink(n,P,perm,f); k=(m,tuple(pm),tuple((i,j) for i in range(m) for j in range(m) if P2[i][j]))
            seen.add(k)
    print(lab,len(seen)); 
    for k in sorted(seen)[:8]: print(k)
