import sys,itertools
sys.path.insert(0,'.')
import lab_three_exits as T
def Q(n,R):
    """three pads joined both ways in pairs with a common exit"""
    ad=lambda i,j:R[i]>>j&1
    for t in itertools.combinations(range(n),3):
        if all(ad(i,j) for i in t for j in t if i!=j) and R[t[0]]&R[t[1]]&R[t[2]]: return True
    return False
def five(n,R):
    """a closed set of five pads with fifteen arcs"""
    return any(all(bin(R[i]).count('1')==3 and not R[i]&~sum(1<<j for j in s) for i in s) for s in itertools.combinations(range(n),5))
for n,f in ((5,'non5.txt'),(5,'reg5.txt'),(6,'reg6.txt'),(6,'non6.txt'),(7,'reg7.txt'),(8,'reg8.txt')):
    S=T.Straight(n); c=[0,0,0,0]
    for l in open(f):
        R=list(map(int,l.split())); a=S.solve([(i,j) for i in range(n) for j in range(n) if R[i]>>j&1]) is None
        b=Q(n,R) or five(n,R); c[2*a+b]+=1
    print(f,'layout and no pattern',c[0],'layout and pattern',c[1],'none without pattern',c[2],'none with pattern',c[3])
