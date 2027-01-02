# two straight slides through three slits: region bounded by z = x y
import random
def hits(p,A):  # dummy
    pass
from fractions import Fraction as Q
def ok_b(p):
    "lines through p meeting slit2 {(1,b,b)} and slit3 {(2,c,2c)}; return b,c"
    X,Y,Z=p
    # Y=b+(X-1)(c-b), Z=b+(X-1)(2c-b)
    m=X-1; # Y=(1-m)b+m c ; Z=(1-m) b+2 m c
    c=(Z-Y)/m; 
    if m==1: return None
    b=(Y-m*c)/(1-m); return b,c
h=Q(1)
def reach2(p):
    "is p (x>2) seen from a point that is seen from s=(-1,0,h)? slits y in [0,1], first slit y in [-1,2]"
    b,c=ok_b(p); r=False
    if 0<=b<=1 and 0<=c<=1:
        if b==c and -1<=2*b-c<=2: r=True       # from the start room
        # from the fan behind slit 1: z=-h x, 0<=x<=1
        f0=2*(b-c); f1=b+h
        if f0<=0<=f1 or f1<=0<=f0: 
            x=Q(0) if f0==f1 else f0/(f0-f1); y=b+(x-1)*(c-b)
            if -(1+x)<=y<=2*(1+x): r=True
    return r
def from_segment(p):
    "seen from the one segment between slit 2 and slit 3: q=(x,-h(1+x)/2,-h x), 1<=x<=2; slit 2 needs y=-h in [0,1]: never"
    return False
P=(Q(3),Q(1,2),Q(3,2))
for X in (Q(5,2),Q(3),Q(7,2)):
  bad=0
  for _ in range(20000):
    y=Q(random.randint(450,550),1000); z=X*y+Q(random.randint(-50,50),1000)
    if reach2((X,y,z))!=(z<=X*y): bad+=1
  print(X,'mismatch with z<=xy:',bad)
