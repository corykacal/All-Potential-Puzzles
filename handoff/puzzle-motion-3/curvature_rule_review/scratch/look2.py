src=open('parts4.py').read().split("if __name__=='__main__':")[0]
exec(src)
L=sorted({int(x) for x in open('bad_h3.tx_0.txt')},key=lambda r:bin(r).count('1'))
mixed={int(x) for x in open('mixed5.txt')}
f=lambda v:format(v,'05b')[::-1]
print(len(L),'left')
from itertools import permutations
maps=[]
for p in permutations(range(5)):
    q=[sum((v>>i&1)<<p[i] for i in range(5)) for v in range(32)]
    maps+=[[1<<(x^g) for x in q] for g in range(32)]
for r in L:
    R=[v for v in range(32) if r>>v&1]; S=set(R)
    c=min(sum(m[v] for v in R) for m in maps)
    print(len(R),'mixed' if c in mixed else 'special',[len(pieces([v for v in R if v^1<<i in S],lambda v:(v^1<<j for j in range(5)))) for i in range(5)],' '.join(f(v) for v in R))
