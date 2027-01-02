"""R8 check 1. The rung wall exactly as drawn in NOTE.md section 3 ("prism over the hold interval and the groove width",
swept by e=(0,1,1)), tested in exact arithmetic in relative displacement space (s,y,v).
A displacement is illegal iff it lies in the INTERIOR of Q'+[0,20B]e; for a full-dimensional convex Q' that is
int(Q')+[0,20B]e, i.e. some t in [0,20B] puts p-te strictly inside every face of Q'."""
from fractions import Fraction as F
EPS,EG=F(1,16),F(1,32); B=1000
def strictly_inside_swept(p,faces,e):
    """faces: list of (normal,h) meaning normal.x<=h.  Is there t in [0,20B] with normal.(p-te)<h for all faces?"""
    lo,hi=F(0),F(20*B); lo_open=hi_open=False
    for nrm,h in faces:
        a=sum(x*y for x,y in zip(nrm,p))-h; b=sum(x*y for x,y in zip(nrm,e))   # need a - t b < 0
        if b==0:
            if a>=0: return False
        elif b>0:
            t=a/b                      # t > a/b
            if t>=lo: lo,lo_open=t,True
        else:
            t=a/b                      # t < a/b
            if t<=hi: hi,hi_open=t,True
    return lo<hi or (lo==hi and not lo_open and not hi_open)
def wall(s0,s1,ya,down=F(0)):
    """-1+eps<=v<=1-eps+(y-ya-eg) over s0<=s<=s1 and ya-eg-down<=y<=ya+eg"""
    return [((-1,0,0),-s0),((1,0,0),s1),((0,-1,0),-(ya-EG-down)),((0,1,0),ya+EG),((0,0,-1),1-EPS),((0,-1,1),1-EPS-ya-EG)]
e=(0,1,1); ya=F(0); s=F(5)
for name,down in (('as drawn',F(0)),('widened by 1/2 below the groove',F(1,2))):
    W=wall(F(1,2),F(9),ya,down)
    print(name)
    for lab,y in (('lower groove edge',ya-EG),('just above it',ya-EG+F(1,10**6)),('centre line',ya),('upper edge',ya+EG)):
        bl=[v for v in (F(j,64) for j in range(-80,81)) if strictly_inside_swept((s,y,v),W,e)]
        print('  handle at',lab,': blocked slider values', (float(min(bl)),float(max(bl))) if bl else 'NONE, the slider may cross from + to -')
    # other rungs, 10 above and below
    for off in (10,20,-10):
        hit=[v for v in (F(j,8) for j in range(-48,49)) for d in (-EG,0,EG) if strictly_inside_swept((s,ya+off+d,v),W,e)]
        print('  rung at offset',off,': blocked values with |v|<=6:',(float(min(hit)),float(max(hit))) if hit else 'none')
