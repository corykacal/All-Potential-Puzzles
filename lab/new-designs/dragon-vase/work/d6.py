import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
import sketch_it as k
fr=[]
for r in (0,90,180,270): k.DROT=r; fr.append(k.start())
k.film(__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"t6.png")),fr,draft=True,tilt=33,yaw=0,columns=2,zoom=1.06)
