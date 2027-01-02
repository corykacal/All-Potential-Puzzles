from sketch_it import *
D=([18,44,86,106],[56,50,52,56],6,[1,1,0,1],124,(24,8,60,192,14,[(120,22,42)]))
B=D[5]; G="#9fb3b8"; c=["white","yellow","white","yellow"]
def sc(x,A,ck): return [(bottle(B),"grey"),(waves(B,0),"navy")]+ship(D,x,A,c)+[(cork(B,ck),"tan")]
s=sc(-150,[90]*4,False); w=sc(48,[90]*4,True)
pair("d1.png",s,w,draft=True,tilt=14,yaw=-14)
