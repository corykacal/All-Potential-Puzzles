import sys,time; sys.path.insert(0,'/root/work/flatturns/lab/parts_map')
from flat_turns import *
exec(open('/tmp/ft1.py').read().split("d=math.hypot")[0].split("import math\n",1)[1])
exec("def corner"+open('/tmp/ft1.py').read().split("def corner")[1].split("lim=")[0])
t=time.time()
g,b,runs=critical(lambda s:rect_room(10,10,s,s),14,15,1e-8,grows='good'); print('square',g,b,math.sqrt(200),b<=math.sqrt(200)<=g,len(runs),time.time()-t)
g,b,runs=critical(lambda s:rect_room(17,6,s,s+1),17.1,20,1e-8,grows='good'); print('rect',g,b,math.hypot(17,6),b<=math.hypot(17,6)<=g,len(runs),time.time()-t)
from scipy.optimize import minimize_scalar
def m(a,b,c):
    f=lambda t:a*math.sin(t)+b*math.cos(t)-c*math.sin(t)*math.cos(t); ts=[i*math.pi/2/2000 for i in range(2001)]; k=min(range(2001),key=lambda i:f(ts[i])); return minimize_scalar(f,bounds=(ts[max(0,k-1)],ts[min(2000,k+1)]),method='bounded',options=dict(xatol=1e-14)).fun
for a_,b_,w in ((30,40,1e-3),(30,40,8),(25,25,5),(20,50,10)):
    t=time.time(); g,b,runs=critical(lambda s:corner(s,w,a_,b_),max(a_,b_)+1,110,1e-7)
    # exact: length c with m(a,b,c)=w
    lo,hi=max(a_,b_),150
    for _ in range(100):
        c=(lo+hi)/2
        if m(a_,b_,c)>=w: lo=c
        else: hi=c
    print('corner',a_,b_,w,g,b,'exact',lo,g-1e-9<=lo<=b+1e-9,len(runs),round(time.time()-t,2),sum(r[2] for r in runs))
