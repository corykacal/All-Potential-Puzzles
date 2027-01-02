import climb2 as c2, fast as f1, pickle
from climb2 import *
r=pickle.load(open("e1.pkl","rb"))
for s,g in r[:60:12]:
    b=board(g); H,c,f=b.hands(minpop=8); print(s,c[1:H+2].tolist())
    bb=f1.Board([geo(a) for a in g["arms"]],g["masts"],[HEAD]+g["rocks"],D=72,d0=-54.,ds=2.)
    H,c,f=bb.hands(minpop=60); K,ck,fk=bb.layers(minpop=60); print("  fine",H,K,c[1:H+2].tolist())
print({k:(round(v,2)) for k,v in g["arms"][0].items()},g["masts"],g["rocks"])
