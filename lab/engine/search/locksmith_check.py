# Locksmith. Solves and plays the three example locks. Run: python locksmith_check.py
import random, time
import locksmith_return as rescr
from locksmith_solve import solve
from locksmith_players import play
P=lambda s:s.split()
ex={'EASY 4 pegs 2 slots 3 deep':('LLRL','LLRR',{'A':P('... lr. ..r rl.'),'B':P('l.r ... rl. r..')}),
    'MEDIUM 5 pegs 3 slots 3 deep':('RLLLR','RLRRL',{'A':P('.rl ..l l.. ... .l.'),'B':P('... r.. lr. ... ...'),'C':P('r.. ..l r.r .rl .r.')}),
    'HARD 5 pegs 3 slots 4 deep':('LLLLL','RRLRR',{'A':P('.... .... ..r. .rl. ....'),'B':P('.r.l lr.. ...l ...r ..l.'),'C':P('lr.. .... r.l. r..l r...')})}
rnd=random.Random(11)
for n,(st,home,sl) in ex.items():
    d,shapes,allok,ways,back,path=solve(st,home,sl)
    H=rescr.reach(home,sl)
    print(n,"| strokes",d,"ways",ways,"| shapes",shapes,"all home",allok,"| start reachable from solved",st in H,"(%d)"%len(H),"| win with cue loss <=0,1,2,3:",back)
    print("   drop a slot:",{k:solve(st,home,{a:b for a,b in sl.items() if a!=k})[0] for k in sl},"| slots visited:",len(path))
    for mode,reps in (('lanes',25),('opaque',25)):
        t0=time.time();r=[]
        while len(r)<reps and time.time()-t0<7: r.append(play(st,home,sl,mode,rnd))
        a=sorted(x[0] for x in r);print("   %-7s runs %d strokes mean %.1f range %d-%d"%(mode,len(r),sum(a)/len(a),a[0],a[-1]))
