# independent check with scipy: all short laps + forward laps
import numpy as np, math, itertools, random
from scipy.optimize import linprog
H=100
def gates(r):
    P={'A':[(80,0),(120,0),(100,-1)],'B':[(200,80),(200,120),(201,100)],'C':[(80,200),(120,200),(100,201)],
       'D':[(0,80),(0,120),(-1,100)],'F':[(30,250),(70,250),(50,251)],'G':[(-50-r,130),(-50-r,170),(-51-r,150)]}
    Q={'A':[(2,-2),(12,-12),(1,-3)],'B':[(2,102),(12,112),(1,103)],'C':[(97,102),(91,106),(98,103)],
       'D':[(97,-4),(91,-12),(98,-5)],'F':[(196,106),(192,112),(197,107)],'G':[(196,-2),(192,-4),(197,-3)]}
    return P,Q
def cyc(g,w):
    n=len(w); N=3*n+2*n
    c=np.zeros(N); c[3*n:]=1
    Aeq=np.zeros((n,N)); A=[];b=np.zeros(4*n)
    for i in range(n): Aeq[i,3*i:3*i+3]=1
    for i in range(n):
        j=(i+1)%n
        for k in range(2):
            for s in (1,-1):
                row=np.zeros(N)
                for t in range(3):
                    row[3*j+t]+=s*g[w[j]][t][k]; row[3*i+t]-=s*g[w[i]][t][k]
                row[3*n+2*i+k]=-1; A.append(row)
    return linprog(c,A_ub=np.array(A),b_ub=b,A_eq=Aeq,b_eq=np.ones(n)).fun
th=math.log(2)/math.log(6)
if __name__=='__main__':
    seen=set();best={0:[], 1:[]}; cnt=0
    for n in range(2,7):
        for w in itertools.product('ABCDFG',repeat=n):
            if any(w[i]==w[i-1] for i in range(n)): continue
            rots=[w[i:]+w[:i] for i in range(n)]; rots+=[x[::-1] for x in rots]
            if min(rots)!=w: continue
            cnt+=1
            for r in (0,1):
                P,Q=gates(r); p,q=cyc(P,w),cyc(Q,w); D=H+r*th/2
                assert abs(p-q)<n*D-1e-7,(w,r,p,q)
                best[r].append(((p-q)/n-D,''.join(w)))
    print(cnt,{r:sorted(b)[-4:] for r,b in best.items()})
    for r in (0,1):
        P,Q=gates(r);D=H+r*th/2;res=[]
        for m in range(1,9):
            for bits in itertools.product((0,1),repeat=m):
                w='';
                for b in bits: w+='ABFG' if b else 'ABCD'
                if min(bits[i:]+bits[:i] for i in range(m))!=bits: continue
                p,q=cyc(P,w),cyc(Q,w); n=len(w)
                exp=sum(10*H+2*r if b else 8*H for b in bits); assert abs(p-exp)<1e-6
                assert p-q<n*D-1e-7; res.append(((p-q)-n*D,w))
        print(r,sorted(res)[-3:])
    random.seed(1)
    for _ in range(600):
        n=random.randint(7,24);w=['A']
        nb={'A':'BDG','B':'ACF','C':'BD','D':'CA','F':'BG','G':'FA'}
        while len(w)<n or w[-1]==w[0]:
            w.append(random.choice(nb[w[-1]] if random.random()<.9 else [x for x in 'ABCDFG' if x!=w[-1]]))
        for r in (0,1):
            P,Q=gates(r);assert cyc(P,w)-cyc(Q,w)<len(w)*(H+r*th/2)-1e-7
    print('ok')
