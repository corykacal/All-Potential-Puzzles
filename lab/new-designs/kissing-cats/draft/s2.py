import sys,time,random,pickle
from model import *
seed=int(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1].isdigit() else 0; rnd=random.Random(seed); T=float(sys.argv[2]) if len(sys.argv)>2 and sys.argv[2].isdigit() else 1; t0=time.time(); best=pickle.load(open('best_1.pkl','rb'))[:2] if seed%2 else []; n=0; N=8; F=48
def rt(): return (rnd.choice([-1,1]),rnd.choice([23,25,27,29,31]),rnd.choice([10,30,60,90,120,150,180,210]),rnd.choice([10,25,40,55,68,76]),rnd.choice([.7,1.4]))
def rp(): return (rnd.choice([-1,1])*rnd.choice([45,55,65,75,90,110]),rnd.choice([22,24,26,28,30,33]),rnd.choice([38,44,58,66,72]))
def build(a,b):
    R=[]
    for c in(a,b):
        ch=[halfheart()]+([paw(*c[1])] if c[1] else []); R+=[HEAD,np.concatenate(ch),tail(c[0][0],c[0][1],c[0][2],c[0][3],c[0][4])]
    return R
def score(a,b):
    C,U=tables(build(a,b),F)
    if not legal(C,U,(0,)*6,F//N): return None
    cnt,dist,h,far,E=bfs(C,U,[0],N,F)
    # heads and heart only
    kiss=[i for i in range(0)]
    return len(h)-1,cnt,int(h[-1]),dec(far,N),round(E/cnt,1)
def mut(c):
    t,p=c; t=list(t); q=rt(); 
    for k in range(5):
        if rnd.random()<.35: t[k]=q[k]
    if rnd.random()<.4: p=rp() if rnd.random()<.8 else None
    return tuple(t),p
if __name__=="__main__":
    while time.time()-t0<T:
        n+=1
        if best and rnd.random()<.7: k=rnd.choice(best[:10]); a,b=mut(k[2]),mut(k[3]); 
        else: a=(rt(),rp()); b=(rt(),rp())
        r=score(a,b)
        if not r: continue
        if any(x[2:4]==(a,b) for x in best): continue
        best.append((r[0],r[1],a,b)+r[2:]); best.sort(key=lambda x:(-x[0],x[6-2+0] if 0 else 0)); best=best[:25]
    print(n,"tried")
    for b in best[:12]: print(b)
    pickle.dump(best,open("best_%d.pkl"%seed,"wb"))
