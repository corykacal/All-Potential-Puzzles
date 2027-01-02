import sys; sys.path.insert(0,"lab")
import numpy as np, crossbar_tilt as C
from test_crossbar_tilt import *
for make,size,cl,e,l in ((C.flush,(4,4,5),.35,0,0),(C.drawers,(4,4,5),.35,0,0)):
    q=make(*size,clear=cl); b=C.space(q,e,l); st=Stack(q,e,l,6000,5); d=st.drift(b["plane"]); s,ok,_=st.run_all()
    ok=d["ok"]&(np.abs(d["eta"]).max((1,2))<b["reach"])
    v=np.where(ok,d["spread_x"].max(1),0); k=v.argmax(); i=d["spread_x"][k].argmax()
    print({a:np.round(c,4) for a,c in b.items()})
    print("spread",v[k],"bar",i,"dx",d["dx"][k,i],"eta",d["eta"][k,i])
    print("u",s["up"][k,i].round(4).tolist()); print("lower n.e1",s["low"][k,:,0,2].round(4),"n.e2",s["low"][k,:,1,2].round(4)); print("yaw l",s["low"][k,:,0,0].round(4),"nod",s["low"][k,:,2,0].round(4))
    print("w x-X",(s["w"][k,:,0]-st.X).round(3),"h",d["h"][k,i],"slides",st.slide_u[k],st.slide_l[k],"z",s["w"][k,:,2],s["o"][k,:,2])
