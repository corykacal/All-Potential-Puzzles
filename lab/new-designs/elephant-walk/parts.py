import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
P=36.0
def S(pts,w): return path2(pts,w)
def arc(cx,cy,r,a0,a1,n=18): return [(cx+r*math.cos(math.radians(a0+(a1-a0)*i/n)),cy+r*math.sin(math.radians(a0+(a1-a0)*i/n))) for i in range(n+1)]
def elephant2(trunk="hold",tail=True,k=1.0):
    body=unary_union([affinity.scale(Point(-2,4).buffer(1,48),9.5*k,8.6*k), rect2(-10.5*k,-12,-4.2*k,4).buffer(.8), rect2(1.2*k,-12,7.2*k,4).buffer(.8)])
    head=Point(7.5*k,7.5*k).buffer(6.4*k,48)
    parts=[body,head]
    if trunk=="hold":                      # hangs, then curls up into a hook
        parts.append(S([(10.5*k,8*k),(12.6,4),(12.9,-1)]+arc(17.3,-3.6,4.4,180,360)+[(21.7,0.5)],3.8))
    if trunk=="up":                        # raised in a greeting: nothing can hang in it
        parts.append(S([(11,7),(15,5.5),(18,8),(19,13),(17.6,17.5)],4.0))
    if tail: parts.append(S([(-10,7.2),(-15.5,7.2),(-18.7,5.4),(-18.7,-3.6)],4.3))
    else: parts.append(S([(-9*k,5*k),(-11.5*k,3*k)],2.2))
    g=unary_union(parts).buffer(.5,12).buffer(-.5,12)
    return g
