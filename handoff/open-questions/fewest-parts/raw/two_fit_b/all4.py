import sys,random;sys.path.insert(0,'lab')
from build4 import *
import itertools
if sys.argv[1]=='4':
    from pair_gates import four_bar_classes
    st=list(itertools.product((0,1),repeat=4))
    for m in four_bar_classes():
        if m: dump(4,[v for i,v in enumerate(st) if m>>i&1],sys.stdout)
else:
    n=int(sys.argv[1]);random.seed(int(sys.argv[2]));st=list(itertools.product((0,1),repeat=n))
    for _ in range(int(sys.argv[3])):
        k=random.randint(*map(int,sys.argv[4:6])); dump(n,random.sample(st,k),sys.stdout)
