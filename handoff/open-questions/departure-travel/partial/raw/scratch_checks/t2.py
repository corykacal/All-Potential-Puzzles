import sys; sys.path.insert(0,'/root/work/one_exit')
from second_try import *
b,a=Q(1,4),Q(3,4)
L2=[(0,),('c',)]
r,s=stack([0,b,a,1],[(L2,b,a)]); th=a;n=6
p=Poses(r,s,n); seeds={x:1+2*abs(p.label(x)-th)+Q(3*x[0],2*n) for x in p.at if x[0]<=n}
B=p.spread(seeds,lambda y:True)
k=0
for x,c in B.items():
    e=prefix_price(p,th,x)
    if e is not None and e!=c:
        k+=1
        if k<12: print(x,float(p.label(x)),e,c,[y for y in p.at if y[0]==n and p.chord(y,x)+seeds[y]==c][:2])
