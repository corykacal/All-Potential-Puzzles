from sketch import *
import time
tray = solid2(rounded(90,60,8),10) - solid2(rounded(80,50,5),10,3)
wall = box(3,30,9).translate([0,-10,2.9])
start=[(tray,"navy"),(wall,"blue"),(ball(8).translate([-25,0,11]),"yellow"),(solid2(star2(10),5,3).translate([25,0,0]),"red")]
win=[(tray,"navy"),(wall,"blue"),(ball(8).translate([-25,0,11]),"yellow"),(solid2(star2(10),5).translate([65,-20,0]),"red")]
t=time.time(); pair("demo_draft.png",start,win,draft=True); print("draft",time.time()-t)
t=time.time(); pair("demo.png",start,win); print("full",time.time()-t)
r=explore((0,0),lambda s:[((i,d),(s[0]+d*(i==0),s[1]+d*(i==1))) for i in (0,1) for d in (-1,1) if 0<=s[i]+d<5],lambda s:s==(4,4)); print({k:v for k,v in r.items() if k[0]!="_"})
