from fast import *; import pickle
for sc,arms,masts in pickle.load(open("b1.pkl","rb"))[:6]:
    t=time.time(); b=Board([(a["x"],a["side"]*a["py"],discs(curl_pts(a["p"],a["R"],a["rin"],a["tr"],a["h"]),3.5,2.2)) for a in arms],masts,[(-98,0,26)]); t1=time.time(); k,c,f=b.layers(); print(sc,k,c[1:k+3],f[1:k+3],round(t1-t,2),round(time.time()-t1,2))
