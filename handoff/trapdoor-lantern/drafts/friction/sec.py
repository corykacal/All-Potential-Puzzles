from rays import *
for z in (-23.5,-20,-12,-9.2,-5,-1,-0.2):
    print("base z",z,"| inner wall x:",[float(t) for t in cast(tri("base"),(28,0,z),(1,0,0))],"| y walls at x=35:",cast(tri("base"),(35,0,z),(0,1,0))[:2],cast(tri("base"),(35,0,z),(0,-1,0))[:2],"| ring x:",[round(20+float(t),2) for t in cast(tri("ring"),(20,0,z),(1,0,0))], [round(20+float(t),2) for t in cast(tri("ring"),(20,4,z),(1,0,0))])
for y in (0.02,2,4,5.5,5.95):
    for z in (96.5,98,99,100,101,102,103,104,105,106,107,108,110,112,112.5,113,113.9):
        print("roof y",y,"z",z,"x:",[round(20+float(t),2) for t in cast(tri("roof"),(20,y,z),(1,0,0))])
for z in (96.5,100,103,106,108,110,112,113.5):
    print("roof z",z,"y walls at x=33:",cast(tri("roof"),(33,0,z),(0,1,0))[:1],"x=35",cast(tri("roof"),(35,0,z),(0,1,0))[:1],"x=37.5",cast(tri("roof"),(37.5,0,z),(0,1,0))[:1])
for z in (-20,-10,0,20,45,69.4,74,85,90,100,110,116):
    print("bar0 z",z,"x:",[round(float(t),2) for t in cast(tri("bar0"),(0,0,z),(1,0,0))],"y at x=35:",cast(tri("bar0"),(35,-20,z),(0,1,0))-20,"y at x=29:",cast(tri("bar0"),(29,-20,z),(0,1,0))-20)
