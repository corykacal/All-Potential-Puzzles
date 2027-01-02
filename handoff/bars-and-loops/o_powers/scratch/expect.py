from math import factorial as f
def E(N, conds=5, gens=3):
    G=f(N); tot=0; best=None
    for k in range(1,N//2+1):
        Cb=2**k*f(k)*f(N-2*k)
        W=0
        for a in range(0,N//6+1):
            for b in range(0,(N-6*a)//3+1):
                c=k-3*a-b
                if c<0: continue
                d=N-6*a-3*b-2*c
                if d<0: continue
                if a==0 and b==0: continue
                W+=1/(6**a*f(a)*f(b)*2**c*f(c)*f(d))
        P=Cb*Cb*W/G
        e=(G/Cb)**3/G*P**conds
        tot+=e
        if best is None or e>best[0]: best=(e,k)
    return tot,best
for N in range(6,61,2 if False else 1):
    if N<26 or N%4==0:
        t,b=E(N); t4,b4=E(N,4)
        print(N,'five conds %.3g'%t,'best k',b[1],'| four conds (collapsed, before the cost of X^n=1) %.3g'%t4,b4[1])
