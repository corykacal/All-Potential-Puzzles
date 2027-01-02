"""Can the marble jam? For a plate at each distance from home, the ball is let down to where it sits and the least friction is found at
which the jaws could squeeze it tight on their own (a jam). Small number = jams easily; 9 = cannot jam. Plain contact statics, no dynamics."""
import json, numpy as np, marble_check as m
P=m.P; rep={}
def sweep(tag,base,i,ds):
    row=[]
    for e in ds:
        o=list(base); o[i]+=e; C=m.rest(o)
        if C is None: row.append((round(float(e),2),None,0)); continue
        c=m.contacts(C,o); who={w for w,_ in c}; low=min((round(float(np.degrees(np.arcsin(-(-v[2]))))) for w,v in c),default=None) if c else None
        row.append((round(float(e),2),round(float(C[2]),2),m.lock_mu([v for _,v in c]),low))
    rep[tag]=row
    jam={mu:[r[0] for r in row if r[1] is not None and r[2]<=mu] for mu in (.3,.4,.5)}
    print(tag,"| sits from",next((r[0] for r in row if r[1] is not None),None),"mm | can jam:",{mu:(f"{min(v)} to {max(v)} mm" if v else "never") for mu,v in jam.items()},flush=True)
D=[.9,1.0,1.2,1.4,1.6,1.8,2.0,2.3,2.6,3.0,4.0,6.0,P]
sweep("h0 last, others home",[0,0,0,0],0,D); sweep("h1 last, others home",[0,0,0,0],1,D); sweep("v0 last, others home",[0,0,0,0],2,D); sweep("v1 last, others home",[0,0,0,0],3,D)
E1=[.3,.6,1,1.5,2,2.5,3,4,5,6,P]
sweep("h0 leaves home, marble standing on both v plates",[0,0,P,P],0,E1)
sweep("h0 leaves home, only v0 away",[0,0,P,0],0,E1)
sweep("v0 moves, only h0 away",[P,0,0,0],2,E1)
json.dump(rep,open(m.H+"/out/marble_friction.json","w"))
