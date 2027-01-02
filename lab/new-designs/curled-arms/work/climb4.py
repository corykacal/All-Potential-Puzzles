import sys,pickle,time,math; import climb3 as c3, climb2 as c2; from ver import *
def sc(g):
    b=fine(g,2.,.5,2.4); k,c,f=ph(b,mp=40); return k+.12*math.log10(1+c[k])
def run(seeds,secs,stalemax=250):
    t0=time.time(); allb=[]; n=0; tops=[]
    while time.time()-t0<secs:
        g=seeds.pop(0) if seeds else c3.rand(4,int(c2.rng.integers(0,2)),2); s=sc(g); 
        if not seeds and s<3: continue
        stale=0;bs=0;T0=.4
        while time.time()-t0<secs and stale<stalemax:
            h=c3.mut(g); q=sc(h); n+=1
            if q>=s or c2.rng.random()<math.exp((q-s)/T0): g,s=h,q
            if s>bs+.01: bs=s; stale=0; allb.append(((s,int(s)),g))
            else: stale+=1
            T0=max(.05,T0*.99)
        allb.sort(key=lambda z:-z[0][0]); allb=allb[:60]; tops.append(round(bs,1))
    print(n,tops,flush=True); return allb
if __name__=="__main__":
    seed,secs,*fn=sys.argv[1:]; c2.init(int(seed)); S=[]
    for f in fn: S+=[g for _,g in pickle.load(open(f,"rb"))[:1]]
    r=run(S,float(secs)); pickle.dump(r,open(f"h{seed}.pkl","wb"))
