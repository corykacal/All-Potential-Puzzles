import sys; sys.path.insert(0,'/tmp/w/unbuilt-sliding/lab/unbuilt_sliding')
import itertools,locksmith_lane as L
from collections import Counter
for rail,lead,ch,pitch in ((4.3,.3,.8,17),(4.3,.2,.8,17),(4.3,.3,.8,16.5)):
    bk=Counter();why=Counter()
    for clear in (.2,.3,.4):
        for er,ep,es in itertools.product((-.2,.2),repeat=3):
            p=dict(L.PICK,rail=rail,lead=lead,chamfer=ch,pitch=pitch,clear=clear,e_rail=er,e_peg=ep,e_slot=es);r=L.check(p,2)
            if r['bad']: bk[clear]+=1;why[(clear,er,ep,es)+r['bad'][0][:3]]+=1
    print(rail,lead,ch,pitch,dict(bk),list(why)[:3],flush=True)
