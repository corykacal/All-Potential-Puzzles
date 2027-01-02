from s1 import *
import time
M=lambda e:tuple({'TL':'TR','TR':'TL','tl':'tr','tr':'tl','BL':'BR','BR':'BL','bl':'br','br':'bl','L':'R','R':'L','EL':'ER','ER':'EL','oTL':'oTR','oL':'oR','oBL':'oBR','oTR':'oTL','oR':'oL','oBR':'oBL','cBL':'cBR','cBR':'cBL','uBL':'uBR','uBR':'uBL','ubl':'ubr','ubr':'ubl'}[x] for x in e)
base=[('TL','tl'),('TL','L'),('BL','L'),('bl','BL'),('tl','EL')]
op=[('TL','oTL'),('L','oL'),('BL','oBL'),('oTL','oL'),('oL','oBL'),('oBL','cBL'),('cBL','uBL'),('uBL','BL'),('uBL','ubl'),('ubl','bl')]
si=[('ubl','ubr'),('bl','br'),('tl','tr')]
def run():
    res=[];t0=time.time()
    for m in range(1<<13):
        ed=[]
        for e in base+[e for k,e in enumerate(op) if m>>k&1]: ed+= [e,M(e)]
        ed+=[e for k,e in enumerate(si) if m>>(10+k)&1]
        A=adj(ed)
        if not connected(A): continue
        # no dangling outer chains except keep
        S,far=full(A)
        if not far: continue
        b=max(far.values())
        junk=sum(len(A[v])==1 for v in A)-2
        res.append((b,len(ed),junk,len(S)-len(far),len(S),m,[s for s in far if far[s]==b][:4]))
    print(len(res),time.time()-t0)
    for k in range(10,36):
        b=sorted([r for r in res if r[1]==k],key=lambda r:-r[0])[:3]
        for r in b: print(k,r)
    
if __name__=="__main__": run()
