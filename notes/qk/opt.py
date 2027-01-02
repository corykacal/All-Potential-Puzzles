# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import numpy as np, itertools
th=np.radians(np.arange(0,90.1,.25))
def span(t,r,h,D):
    al=np.arcsin(h/r); m=np.arccos(D/r) if D<r else -1
    left=-r*np.sin(np.minimum(t+al,m)); right=-D*np.tan(t)+h/np.cos(t)
    ok=(r*np.cos(t-al)>D)|((t-al)<m)
    return np.where(ok&(m>0),right-left,-9)
def V(a,rA,hA,b,rB,hB,wc,e=.15,hi=7.3):
    lo,up=0,4
    t=th[:-1]
    for _ in range(12):
        v=(lo+up)/2
        s=np.maximum(span(t,rA,hA,a+v),span(np.pi/2-t[1:],rB,hB,a+v)[np.r_[0,np.arange(len(t)-1)]] if 0 else span(np.pi/2-np.maximum(t,1e-3),rB,hB,a+v))
        ok=np.all((s>wc+e)|(rB*np.sin(t)-b>v))
        lo,up=(v,up) if ok else (lo,v)
    return lo
res=[]
for a,rA,hA,dB,hB,wc in itertools.product((4,4.2,4.5),(6.6,7,7.4,7.8),(2.6,2.8,3.0,3.2,3.4),(2.4,2.8,3.2),(1.2,1.3),(3.4,3.6)):
    if a-hA<1.1: continue
    b=rA+1.0; rB=b+dB
    if wc-2*hB<1.0: continue
    sweep=(rB*rB-b*b)**.5
    res.append((V(a,rA,hA,b,rB,hB,wc),-rB,-sweep,(a,rA,hA,b,rB,hB,wc)))
res.sort(reverse=True)
print('old',V(4,6.6,2.8,7.6,10,1.2,3.6))
seen=set()
for r in res:
    k=-r[1]
    if k in seen: continue
    seen.add(k); print([round(x,2) for x in r[:3]],r[3])
