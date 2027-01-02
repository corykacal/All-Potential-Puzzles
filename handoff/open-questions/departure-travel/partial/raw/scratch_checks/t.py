import sys,time; sys.path.insert(0,'/root/work/one_exit')
from second_try import *
t=time.time()
b,a=Q(1,4),Q(3,4)
L2=[(0,),('c',)]
L3=[(0,'c'),('c','d')]
for name,m,c,th,n in [("two a=th",[0,b,a,1],[(L2,b,a)],a,6),("path a=th",[0,b,a,1],[(L3,b,a)],a,5),("two inner mark",[0,b,Q(1,2),a,1],[(L2,b,a)],a,6),("th>a",[0,b,a,1],[(L2,b,a)],Q(7,8),6),("th>a path",[0,b,Q(1,2),1],[(L3,b,Q(1,2))],Q(3,4),5),("th=1",[0,Q(1,2),1],[(L3,0,1)],Q(1),5)]:
    r,s=stack(m,c); print(name,prefix_gaps(r,s,th,n),time.time()-t,flush=True)
for inner in [(Q(3,4),Q(1,4),Q(1,8)),(Q(3,4),Q(5,8),Q(1,8)),(Q(1,2),Q(1,8)),(Q(1,2),),()]:
    for n,d in ((8,1),(8,2),(8,4)): print([str(i) for i in inner],n,d,turning_price(inner,n,d), 13+2*Q(d,2*n)*(1-2*inner[1]) if len(inner)==3 else '',time.time()-t,flush=True)
