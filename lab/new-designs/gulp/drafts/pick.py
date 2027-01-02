import sys; sys.path.insert(0,".."); from solve import *
b=Box(); keys=[k+str(x)+str(y) for k in "Ls" for x in range(5) for y in range(3)]
keys=[k for k in keys if not(k[0]=="L" and k[1]=="2" and (fang(k)[1]&TONGUE or fang(k)[2]&TONGUE))]
from collections import Counter
res=[]; hist=Counter()
def pk(r): return np.packbits(r)
S={k:b.ok(k,True) for k in keys}; F={k:b.ok(k,False) for k in keys}
for L in [k for k in keys if k[0]=="L"]:
    for n in (1,2,3):
        for ss in itertools.combinations([k for k in keys if k[0]=="s" and k[1:]!=L[1:]],n):
            r=S[L].copy()
            for s in ss: r&=S[s]
            c=int(r.sum()); hist[n,"0" if c==0 else "1" if c==1 else "2-5" if c<6 else "6-30" if c<31 else "31+"]+=1
            if c==1:
                i=int(np.flatnonzero(r)[0]); cup=sum(1 for s in ss if int(b.C[i])&fang(s)[1]); f=F[L].copy()
                for s in ss: f&=F[s]
                res.append((cup,int(f.sum()),L,ss,i))
print(hist)
res.sort(key=lambda t:(-t[0],-t[1]))
for cup in (3,2,1):
    print("cups",cup)
    for r in [r for r in res if r[0]==cup][:14]: print(r)
import pickle; pickle.dump(res,open("/tmp/res15.pkl","wb"))
