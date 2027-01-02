from spectrum import *
ex=main([3]*5,100)
for k,c in ex.items():
    R={}
    for i,j in combinations(range(5),2):
        S={(p[i],p[j]) for p in c}; bad=[(a,b) for a in range(3) for b in range(3) if (a,b) not in S]
        if bad: R[i+1,j+1]=bad
    # minimal posts: which are needed
    print(k,len(c),R)
