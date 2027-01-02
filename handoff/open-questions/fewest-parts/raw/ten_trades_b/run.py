import sys; sys.path.insert(0,'.')
from chk import verify
L=open(sys.argv[1]).read().strip().split('\n')
core=L[-5][5:]; T=[]
for l in L[-4:]:
    a,b=l[2:].split(' B '); T.append((a,b))
r=verify(core,T); print(r); print(sorted({k for k,o in r.values() if o}), all(o for k,o in r.values())); print(L[-6])
