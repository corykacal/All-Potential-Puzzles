import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
import numpy as np
D=50
def rotz(m,a): return m.rotate([0,0,a])
def cat(c1,c2,c3,eye,hd,ch,tl,x,flip,tailpath,paw):
    # all drawn facing +x then turned
    base=revolve2([(0,0),(19,0),(21,3),(21,12),(19,22),(15.5,30),(0,30)])
    for s in(-1,1):
        base+= (ball(6).scale([1.5,1,.8]).translate([17,s*9,4.5]))^box(80,80,60)
    tail=sweep_tube(tailpath,4.2)^box(200,200,200)
    chest=revolve2([(0,30.8),(15.5,30.8),(15.5,34),(13,48),(11,56),(0,56)])
    pw=sweep_tube(paw,4)
    head=ball(16,64).scale([.95,1.05,.9]).translate([0,0,70]) ^ box(60,60,60).translate([0,0,57])
    for s in(-1,1):
        ear=Manifold.batch_hull([ball(2).translate([0,s*13,80]),ball(2).translate([2,s*4,84]),ball(2).translate([-4,s*8,80]),ball(1.3).translate([0,s*12.5,95])])
        head+=ear
    muzzle=ball(6.5).scale([.9,1.2,.75]).translate([13.5,0,65.5]); head+=muzzle
    nose=ball(2.2).scale([.8,1.3,.8]).translate([19.3,0,68])
    eyes=[ball(3.1).scale([.5,1,1.1]).translate([13.6,s*6.2,73.5]) for s in(-1,1)]
    pup=[box(1.2,1.3,5).translate([15.1,s*6.3,71]) for s in(-1,1)]
    P=[]
    def put(m,a,c): P.append((m.rotate([0,0,a+flip]).translate([x,0,6]),c))
    put(base,tl,c1); put(tail,tl,c1); put(chest,ch,c2); put(pw,ch,c2); put(head,hd,c1); put(nose,hd,"red")
    for e in eyes: put(e,hd,eye)
    for e in pup: put(e,hd,"black")
    return P
def arc(r,a0,a1,z0,z1,n=14,cx=0,cy=0):
    return [(cx+r*math.cos(math.radians(a0+(a1-a0)*k/n)),cy+r*math.sin(math.radians(a0+(a1-a0)*k/n)),z0+(z1-z0)*(k/n)**1.6) for k in range(n+1)]
tailA=[(-15,0,6)]+arc(26,180,300,6,34)
pawA=[(9,6,44),(17,8,44),(22,7,52),(23,6,58)]
base=solid2(rounded(D+62,62,26),6)
def scene(A,B):
    return [(base,"grey")]+cat("navy","navy","navy","yellow",*A,-D/2,0,tailA,pawA)+cat("orange","orange","orange","lime",*B,D/2,180,tailA,pawA)
win=scene((0,0,0),(0,0,0))
start=scene((150,-100,60),(-120,170,120))
pair("cats1.png",start,win,draft=True,tilt=22,yaw=-12)
