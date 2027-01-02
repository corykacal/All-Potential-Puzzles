from geo import *
import time; t=time.time()
b=base(); c=cap(); ch=channel(); d=dragon()
B,CA=b-ch,c-ch
print(B.volume(),CA.volume(),d.volume(),time.time()-t, B.decompose().__len__(), CA.decompose().__len__())
pair("t1.png",[(B,"blue"),(CA.translate([0,0,40]),"blue"),(d.translate([90,0,0]),"yellow")],[(B,"blue"),(CA,"blue"),(d,"yellow")],draft=True,tilt=15)
