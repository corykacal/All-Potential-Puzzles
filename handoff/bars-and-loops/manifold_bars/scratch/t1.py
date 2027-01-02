from sat4 import *
K4=[(0,1),(1,1),(0,-1),(1,-1)]
K4b=[(0,1),(1,1),(2,1),(3,1)]
K4c=[(0,1),(1,1),(0,-1),(2,1)]
for K in (K4,K4b,K4c):
    for n in (3,4):
        for p0 in product(range(n),repeat=4):
            r=solve([n]*4,p0,K,verbose=False)
            if r:
                P,R=r; cs=components(P); print(K,n,p0,len(P),[(len(c),euler(c)) for c in cs]); break
        else: print(K,n,'none')
# five bars, 3 positions: five-cycle
K5=[(0,1),(1,1),(2,1),(3,1),(4,1)]
r=solve([3]*5,(0,0,0,0,0),K5)
if r:
    P,R=r; cs=components(P); print(len(P),[(len(c),euler(c)) for c in cs])
