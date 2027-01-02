from climb import *; sys.argv=["",1,1]
for s,g in pickle.load(open("c1.pkl","rb"))[:4]:
    b=Board([geo(a) for a in g["arms"]],g["masts"],[HEAD]+g["rocks"],D=D,d0=-54.,ds=ds); t=time.time(); k,c,f=b.hands(); print(round(s,2),k,c[1:k+2],f[1:k+2],round(time.time()-t,2))
