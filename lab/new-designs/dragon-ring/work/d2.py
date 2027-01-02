import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),".."))); from parts import *
sh=[tuple(map(float,s.split(","))) for s in open(__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"best.txt"))).read().split()]
R=45; st=list(map(int,sys.argv[1].split(","))); gl=list(map(int,sys.argv[2].split(",")))
pair(sys.argv[3],scene(sh,st,R),scene(sh,gl,R,[90,-70,0]),draft=True,tilt=52,yaw=0)
