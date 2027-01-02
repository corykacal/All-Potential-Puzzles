from m import *
h=dict(s=3,a=2,b=3,x=1,y=1,t=0)
E=[('s','a','P'),('a','b','Q'),('b','t','P'),('a','x','P'),('x','y','P')]
for one in (0,1):
    m=und(E)
    if one: m['x']=[('y','P')]; m['y']=[]
    for C in (0,25):
        p=P(m,'s',['t'],h,C=C); print(one,C); p.report()
