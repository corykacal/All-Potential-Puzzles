import sys; sys.path.insert(0,'..'); from sketch_it import *
st=[(10,11),(20,21)]; f=moves(graph(st)); s0=tuple(canon(tuple(x)) for x in ([0,1,12,13,14,15,2],[5,4,3,18,19,20],[8,9,6,7,10]))
RR=region(f,s0); d=to_goal(f,RR)
c=[s for s in RR if d[s]==22 and sum(a in MID and b in MID for a,b in zip(s[1],s[1][1:]))==5]
print(len(c)); [print(x) for x in c]
w=[x for x in RR if won(x)]
pair('d1.png',scene(c[0],st),scene(w[3],st,[88,-92,0]),draft=True,tilt=48,yaw=-12)
film('d2.png',[scene(x,st) for x in c[:12]],draft=True,tilt=80,yaw=0,columns=4)
