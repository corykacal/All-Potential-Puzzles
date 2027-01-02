import sys
sys.argv=['x','h2.txt','0','0']
src=open('parts2.py').read().split("if __name__=='__main__':")[0]
exec(src)
L=sorted({int(x) for x in open('bad_h2.tx_0.txt')},key=lambda r:bin(r).count('1'))
f=lambda v:format(v,'05b')[::-1]
for r in L[:2]:
    R=[v for v in range(32) if r>>v&1]; S=set(R)
    print(len(R),[f(v) for v in R])
    print(' edges',[(f(v),f(v^1<<i)) for v in R for i in range(5) if not v>>i&1 and v^1<<i in S])
    sq=[(f(v),i,j) for v in R for i in range(5) for j in range(i+1,5) if not v>>i&1 and not v>>j&1 and {v^1<<i,v^1<<j,v^1<<i^1<<j}<=S]
    print(' squares',sq)
    for i in range(5):
        print('  switch',i,'regions',[[f(v) for v in p] for p in pieces(S,lambda v:(v^1<<j for j in range(5) if j!=i and v^1<<j in S))],'walls',len(pieces([v for v in R if v^1<<i in S],lambda v:(v^1<<j for j in range(5)))))
