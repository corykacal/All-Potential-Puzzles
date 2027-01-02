import sys,time
sys.path.insert(0,'/home/user/swarm/planar_part_review/lab')
import planar_part_review as r
t=time.time()
def lapse(s):
    global t; print(s,round(time.time()-t,2),flush=True); t=time.time()
out,near,sq,home=r.report(); lapse('report')
w=r.lap((1,1),home); rec=r.shrink_twice(near,sq,w); lapse('shrink'); print(len(rec)); u,l=r.replay(w,rec,sq); print(len(u),len(set(u)),l); lapse('replay')
for n,c in r.controllers().items(): print(n,len(c[0]),r.fiber_cases(*c)); lapse(n)
for s,words in [(1,[[1,1]]),(2,[[1,2,-1,-2]])]:
    p=r.text_plan(s,words); lapse('plan'); r.check_plan(*p); lapse('check'); n,q=r.plan_space(*p); print(len(n)); lapse('space'); print(r.betti(n,q,2)); lapse('betti'); print(r.maps_of_space(n,q)); lapse('maps')
