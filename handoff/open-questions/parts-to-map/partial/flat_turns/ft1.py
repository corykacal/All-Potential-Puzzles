import sys; sys.path.insert(0,'/root/work/flatturns/lab/parts_map')
from flat_turns import *
import math
def rect_room(l,w,A,B):
    return dict(freedoms=[dict(name='x',kind='shift',range=[0,A]),dict(name='y',kind='shift',range=[0,B]),dict(name='a',kind='turn',range=[0,2*math.pi],cyclic=True,cells=16)],
     parts=[dict(name='Room',flat=room(0,0,A,B)),dict(name='Bar',at=['x','y'],turn={'a':1},flat=[box(-l/2,-w/2,l/2,w/2)])],
     start=dict(x=A/2,y=B/2,a=0),goal={'in':{'a':[math.pi,math.pi]}})
d=math.hypot(10,10)
for A in (d+1e-1,d+1e-3,d-1e-3,d-.1):
    r=solve(rect_room(10,10,A,A)); r.pop('path',None); print(A-d,r)
def corner(l,w,a=30,b=40,L=150):
    # vertical corridor of width a (x in 0..a), horizontal corridor of width b (y in 0..b); corner at origin
    walls=[box(-5,-5,L+5,0),box(-5,0,0,L+5),box(a,b,L+5,L+5),box(0,L,a,L+5),box(L,0,L+5,b)]
    return dict(freedoms=[dict(name='x',kind='shift',range=[0,L]),dict(name='y',kind='shift',range=[0,L]),dict(name='a',kind='turn',range=[0,2*math.pi],cyclic=True,cells=16)],
     parts=[dict(name='Walls',flat=walls),dict(name='Rod',at=['x','y'],turn={'a':1},flat=[box(-l/2,-w/2,l/2,w/2)])],
     start=dict(x=a/2,y=L-l/2-1,a=math.pi/2),goal={'in':{'x':[L/2,L],'y':[0,b]}})
lim=(30**(2/3)+40**(2/3))**1.5
print(lim)
for l in (lim-1,lim-.01,lim+.01,lim+1):
    r=solve(corner(l,1e-3)); r.pop('path',None); print(l-lim,r)
